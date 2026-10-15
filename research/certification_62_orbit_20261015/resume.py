"""Resume the unchanged 6_2 driver using an exactly equivalent polynomial update."""
import argparse,hashlib,inspect,json,random,runpy,sys,time
import tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];H=ROOT/'research/certification_62_20261015'
sys.path.insert(0,str(ROOT/'twobridge'))
sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
from sage.all import matrix,vector,lcm
from annihilation_trace import ForwardTrace
from annihilation_checks import polynomial_shift
from skein_store import Store,digest
from status import export_atomic
from exact_division import exact_quotient,replacement,verify as verify_division
from fast_parse import parse_polynomial,verify as verify_parse,orbit_replay_replacement
import annihilation_checks,certify_stored_annihilation
ORIGINAL=ForwardTrace.advance

def scaled_polynomial(self,p,power):
    terms=p.dict()
    if not terms:return self.K(0)
    denominator_power=max(0,-min(i+power for i,j in terms))
    numerator=self.B({(i+power+denominator_power,j):c for (i,j),c in terms.items()})
    # If the denominator is nonconstant, at least one numerator term has
    # t-exponent zero, so the numerator and monomial denominator are coprime.
    return self.K(numerator,self.B.gen(0)**denominator_power)

def advance(self,row,matrix=None):
    if matrix is None or matrix.base_ring()!=self.B:return ORIGINAL(self,row,matrix)
    try:polys=[self.B(c) for c in row]
    except (TypeError,ValueError):return ORIGINAL(self,row,matrix)
    shifted=[polynomial_shift(self,c) for c in polys];low=min(e for c,e in shifted)
    v=vector(self.B,[c*self.B.gen(0)**(e-low) for c,e in shifted])
    return vector(self.K,[scaled_polynomial(self,c,low) for c in v*matrix])

def verify():
    trace=json.loads((H/'trace.json').read_text());S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial'])
    store=Store(ROOT/'out/certification_62_20261015/family.sqlite')
    with store.connect() as db:
        tasks=[r[0] for r in db.execute("SELECT task FROM skein_bindings WHERE kind='H_certificate'")]
        inputs=[(task,json.loads(payload)) for task,payload in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='input'")]
    task=next(task for task,value in inputs if value.get('schema')=='6_2-U-first-Hhat-v1' and value['trace']==trace)
    den=lcm([c.denominator() for c in S.T.list()]);T=matrix(S.B,S.T*den);tests=[]
    for i in range(4):
        row=vector(S.B,store.get(task,'orbit',i)['row']);start=time.perf_counter();a=ORIGINAL(S,row,T);middle=time.perf_counter();b=advance(S,row,T);end=time.perf_counter()
        if a!=b:raise ValueError('real orbit mismatch')
        tests.append({'orbit':i,'original_seconds':middle-start,'polynomial_seconds':end-middle})
    rng=random.Random(62015);tt,ss=S.B.gens()
    for _ in range(12):
        row=vector(S.B,[sum((rng.randrange(-2,3)*tt**rng.randrange(8)*ss**rng.randrange(5) for j in range(3)),S.B(0)) for i in range(S.n)])
        if ORIGINAL(S,row,T)!=advance(S,row,T):raise ValueError('random polynomial mismatch')
    division_tests=verify_division(S.B)
    parse_tests=verify_parse(S.B)
    method,method_proof=replacement(ForwardTrace.left_multiple)
    with tempfile.TemporaryDirectory() as folder:
        one=ForwardTrace([['z']],['1']);two=ForwardTrace([['z']],['1'])
        old_store=Store(Path(folder)/'old.sqlite');new_store=Store(Path(folder)/'new.sqlite')
        old=one.left_multiple([one.K(1)],old_store,'test',lambda s:None)
        two.advance=advance.__get__(two,ForwardTrace)
        new=method(two,[two.K(1)],new_store,'test',lambda s:None)
        if old!=new:raise ValueError('whole left-multiple regression mismatch')
        for slot in old_store.slots('test','orbit'):
            if old_store.get('test','orbit',slot)!=new_store.get('test','orbit',slot):raise ValueError('normalized orbit changed')
    receipt={'schema':'exact-polynomial-orbit-advance-v1','parent':task,'saved_orbits_checked':tests,'random_vectors_checked':12,
             'proof':'For each p, polynomial_shift writes p(t,t^-4*s)=t^e*p0(t,s). A common minimum e factors out of the entire row. Polynomial row-matrix multiplication followed by restoring t^e equals the original rational dot products coordinate by coordinate.',
             'source':Path(__file__).read_text(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'original_advance_sha256':hashlib.sha256(inspect.getsource(ORIGINAL).encode()).hexdigest()}
    receipt['exact_division']={'tests':division_tests,'whole_left_multiple_regression':True,
                               'replacement':method_proof,'source':inspect.getsource(exact_quotient)}
    receipt['fast_parse']={'tests':parse_tests,'source':inspect.getsource(parse_polynomial),
                           'replay_replacement':orbit_replay_replacement(annihilation_checks.orbit_rows)[1]}
    store.put(task,'advance_equivalence',digest(receipt),receipt)
    # Timings are observations; keep each verified run rather than overwrite it.
    target=H/('orbit_acceleration_'+digest(receipt)[:16]+'.json')
    export_atomic(target,(json.dumps(receipt,indent=2)+'\n').encode());print('VERIFIED',target,flush=True)
    return receipt

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--verify-only',action='store_true');args=p.parse_args()
    verify()
    if not args.verify_only:
        ForwardTrace.advance=advance
        ForwardTrace.left_multiple=replacement(ForwardTrace.left_multiple)[0]
        replay=orbit_replay_replacement(annihilation_checks.orbit_rows)[0]
        annihilation_checks.orbit_rows=replay
        certify_stored_annihilation.orbit_rows=replay
        print('EXACT_POLYNOMIAL_ADVANCE_ENABLED',flush=True)
        sys.path.insert(0,str(H))
        sys.argv=[str(H/'run.py')]
        runpy.run_path(str(H/'run.py'),run_name='__main__')
