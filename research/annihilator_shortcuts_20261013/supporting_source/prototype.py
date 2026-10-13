"""Research GF(p)(A) shared moments; candidates require exact QQ(A) replay."""
import contextlib, functools, hashlib, sys, time
from pathlib import Path
from sage.all import GF, QQ, ZZ, PolynomialRing, LaurentPolynomialRing, previous_prime
import u_moment_engine as M
import mixed_fusion_tree as MIX
import fusion_bilinear as B
import fusion_block_loop as BLOCK
import fusion_tangle as T
import relative_fusion as F
from skein_store import digest

VERSION = 'symbolic-moment-crt-research-1'
ACTIVE = False
MODULES = (M.KL, T, F, MIX, B, BLOCK, M)

def manifest():
    return {str(Path(m.__file__).resolve()): hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest()
            for m in MODULES+(sys.modules[__name__],)}

@contextlib.contextmanager
def field(prime):
    """Single-worker only. Preserve original cached wrappers and their contents."""
    global ACTIVE
    prime = ZZ(prime)
    if prime == 2 or not prime.is_prime():
        raise ValueError('odd prime required')
    if ACTIVE:
        raise RuntimeError('coefficient contexts cannot nest')
    ACTIVE = True
    replacements = {}; restored = []; globals_saved = []
    try:
        # All aliases in affected evaluator modules are isolated, including norm/act.
        originals = {id(v): v for mod in MODULES for v in vars(mod).values()
                     if hasattr(v, 'cache_clear') and hasattr(v, '__wrapped__')}
        sigma = M.KL.ColouredBraid.sigma_matrix
        originals[id(sigma)] = sigma
        for key, value in originals.items():
            replacements[key] = functools.lru_cache(maxsize=value.cache_parameters()['maxsize'],
                                                     typed=value.cache_parameters()['typed'])(value.__wrapped__)
        for mod in MODULES:
            if mod is None: continue
            for name, value in list(vars(mod).items()):
                if id(value) in replacements:
                    restored.append((mod, name, value)); setattr(mod, name, replacements[id(value)])
        restored.append((M.KL.ColouredBraid, 'sigma_matrix', sigma))
        M.KL.ColouredBraid.sigma_matrix = replacements[id(sigma)]
        for mod, names in ((M.KL, ('R','A','LR')), (F, ('R','A','P','xx','xp','yy','delta'))):
            globals_saved.extend((mod, name, getattr(mod, name)) for name in names)
        base = GF(prime)
        M.KL.R = PolynomialRing(base, 'A').fraction_field(); M.KL.A = M.KL.R.gen()
        M.KL.LR = LaurentPolynomialRing(base, 'A')
        F.R, F.A = M.KL.R, M.KL.A
        F.P = PolynomialRing(F.R, names=('x','xp','y')); F.xx,F.xp,F.yy = F.P.gens()
        F.delta = -F.A**2-F.A**-2
        yield M.KL.R
    finally:
        for mod, name, value in reversed(globals_saved): setattr(mod, name, value)
        for mod, name, value in reversed(restored): setattr(mod, name, value)
        ACTIVE = False


def encode(value):
    out = {}
    for w, rational in value.dict().items():
        n,d = rational.numerator(),rational.denominator(); lead = d.leading_coefficient()
        out[str(w)] = {'n': {str(e): int(c/lead) for e,c in n.dict().items()},
                       'd': {str(e): int(c/lead) for e,c in d.dict().items()}}
    return out


def fiber(diagram,a,b,prime,store=None,method='bilinear',max_states=20000):
    design = {'schema': VERSION, 'diagram': diagram, 'labels':[a,b], 'prime':int(prime),
              'method':method,'source':manifest(), 'field':'GF(p)(A)', 'A_specialized':False}
    task = digest(design)
    if store: store.put(task,'fiber_design',0,design)
    with field(prime):
        old = store.get(task,'fiber',0) if store else None
        if old is not None: return old,task,True
        try:
            start=time.perf_counter()
            value,stats=M.evaluate(diagram,a,b,store,task,max_states,method)
            result={'coefficients':encode(value),'stats':stats,'seconds':time.perf_counter()-start}
        except (ZeroDivisionError, ArithmeticError) as exc:
            result={'exceptional_prime':int(prime),'reason':type(exc).__name__+': '+str(exc)}
        if store: store.put(task,'fiber',0,result)
        return result,task,False


def signature(data):
    return tuple(sorted((int(w),max(map(int,c['n']),default=-1),max(map(int,c['d'])))
                        for w,c in data.items()))


def flatten(data):
    return {(int(w),kind,int(e)):int(c) for w,nd in data.items()
            for kind,poly in nd.items() for e,c in poly.items()}


def candidate(residues,modulus):
    W=PolynomialRing(M.KL.R,'w'); w=W.gen(); coeffs={}
    for (degree,kind,exponent),value in residues.items():
        q=ZZ(value).rational_reconstruction(ZZ(modulus))
        coeffs.setdefault(degree,{'n':M.KL.R(0),'d':M.KL.R(0)})[kind] += q*M.KL.A**exponent
    return W(sum(nd['n']/nd['d']*w**d for d,nd in coeffs.items()))


def reconstruct(diagram,a,b,store=None,method='bilinear',max_states=20000,max_primes=6):
    """Certify only by exact char-zero replay; no unsupported height claim."""
    groups={}; records=[]; exact=None; verify_seconds=0; crt_seconds=0
    prime=536870909
    for _ in range(max_primes):
        result,task,cached=fiber(diagram,a,b,prime,store,method,max_states)
        records.append({'task':task,'prime':prime,'cached':cached,
                        'modular_seconds':result.get('seconds',0),'exceptional': 'exceptional_prime' in result})
        if 'coefficients' in result:
            start=time.perf_counter(); data=result['coefficients']; sig=signature(data)
            modulus,residues=groups.get(sig,(1,{})); values=flatten(data)
            inv=pow(modulus%prime,-1,prime)
            residues={key:residues.get(key,0)+modulus*((values.get(key,0)-residues.get(key,0))*inv%prime)
                      for key in residues.keys()|values.keys()}
            modulus*=prime;groups[sig]=(modulus,residues)
            try: proposal=candidate(residues,modulus)
            except (ValueError,ArithmeticError): proposal=None
            crt_seconds+=time.perf_counter()-start
            if proposal is not None:
                if exact is None:
                    start=time.perf_counter();exact,_=M.evaluate(diagram,a,b,max_states=max_states,method=method)
                    verify_seconds+=time.perf_counter()-start
                if proposal == exact:
                    receipt={'version':VERSION,'fibers':records,'crt_seconds':crt_seconds,
                             'exact_verification_seconds':verify_seconds,'certification':'exact QQ(A) shared-moment equality',
                             'symbolic_A':True,'degree_signature_groups':len(groups),'moments':str(proposal)}
                    if store: store.put(digest(receipt),'certified',0,receipt)
                    return proposal,receipt
        prime=int(previous_prime(prime))
    raise RuntimeError('no certified candidate within prime budget; fibers retained')
