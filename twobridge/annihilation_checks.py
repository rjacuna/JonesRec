"""Exact polynomial orbit replay and version-bound verification milestones."""
import hashlib
import platform
from pathlib import Path
from sage.all import QQ,PolynomialRing,vector,lcm
from sage.env import SAGE_VERSION
from skein_store import digest
from trefoil_pipeline import ROOT


def implementation_manifest():
    # Bind a conservative superset of transitive local Python dependencies.
    # Source bytes are retained content-addressed alongside each producer task.
    files={}
    for directory in ('twobridge','skein','aj'):
        for p in sorted((ROOT/directory).rglob('*.py')):
            if '.ipynb_checkpoints' not in p.parts:
                files[str(p.relative_to(ROOT))]=hashlib.sha256(p.read_bytes()).hexdigest()
    return {'files':files,'backend':{'sage':SAGE_VERSION,'python':platform.python_version()}}


def preserve_sources(store,task,manifest):
    if store.get(task,'implementation',0)==manifest:return
    # Include the read-only parent when running in a private worker shard.
    # Existing source facts need not be copied into every diagram job.
    existing=set(store.slots('annihilation-source-snapshots','source'))
    with store.batch() as batch:
        for name,sha in manifest['files'].items():
            if sha in existing:continue
            p=ROOT/name;raw=p.read_bytes()
            if hashlib.sha256(raw).hexdigest()!=sha:raise ValueError('source changed during task construction')
            batch.put('annihilation-source-snapshots','source',sha,raw.decode())
        batch.put(task,'implementation',0,manifest)


def milestone(store,task,name,inputs,compute):
    key=digest(inputs)
    old=store.get(task,'checked_'+name,key) if store else None
    from certification_progress import stage, report
    if old is not None:
        report('milestone_reused', task=task, milestone=name)
        return old
    with stage(name, task=task):
        value=compute()
        if store:store.put(task,'checked_'+name,key,value)
    return value


def polynomial_shift(S,p):
    """sigma(p)=p(t,t^-4*s), as a polynomial times one Laurent t unit."""
    terms=p.dict()
    if not terms:return S.B(0),0
    low=min(i-4*j for i,j in terms)
    low=min(0,low)
    return S.B({(i-4*j-low,j):a for (i,j),a in terms.items()}),low


def orbit_rows(S,H,R,store=None,task=None,saved=None):
    """Check initial binding, EVERY orbit link, and exact dependence.

    Saved rows are untrusted witnesses. Hashes and a dependence alone do not
    certify that they represent powers of the actual transition.
    """
    count=len(R)
    if saved is None:
        saved=[store.get(task,'orbit',i) for i in range(count)] if store else [None]*count
        if len(saved)!=count:saved=[None]*count
        if store:
            saved=[r if r is not None else store.get(task,'verified_orbit_witness',i) for i,r in enumerate(saved)]
        if any(r is None for r in saved):
            # Work directly with primitive polynomial rows and ONE scale.
            # Never distribute a growing rational scale through a dense row.
            denT=lcm([c.denominator() for c in S.T.list()])
            from sage.all import matrix,gcd
            Tp=matrix(S.B,S.T*denT)
            def primitive(row,scale):
                content=gcd(list(row))
                if content:return vector(S.B,[c//content for c in row]),scale*content
                return row,S.K(1)
            for i in range(count):
                if saved[i] is not None:continue
                if i==0:
                    target=S.observe(H);den=lcm([c.denominator() for c in target])
                    p,scale=primitive(vector(S.B,[S.B(c*den) for c in target]),S.K(1)/den)
                else:
                    previous=saved[i-1];row=vector(S.B,previous['row'])
                    shifted=[polynomial_shift(S,c) for c in row];low=min(power for c,power in shifted)
                    p=vector(S.B,[c*S.B.gen(0)**(power-low) for c,power in shifted])*Tp
                    p,scale=primitive(p,S.shift(S.K(previous['scale']))*S.t**low/denT)
                entry={'row':list(map(str,p)),'scale':str(scale)};saved[i]=entry
                if store:store.put(task,'verified_orbit_witness',i,entry)
    if len(saved)!=count:raise ValueError('orbit witness length differs from multiplier')
    rows=[vector(S.B,r['row']) for r in saved];scales=[S.K(r['scale']) for r in saved]
    if any(len(r)!=S.n for r in rows) or any(not a for a in scales):raise ValueError('invalid orbit dimensions or zero scale')
    def initial():
        target=S.observe(H)
        if any(scales[0]*p!=c for p,c in zip(rows[0],target)):raise ValueError('orbit initial observation mismatch')
        return {'verified':True}
    milestone(store,task,'orbit_initial',{'H':list(map(str,H)),'row':saved[0]},initial)
    denT=lcm([c.denominator() for c in S.T.list()])
    from sage.all import matrix
    Tp=matrix(S.B,S.T*denT)
    for i in range(count-1):
        def link(i=i):
            shifted=[polynomial_shift(S,c) for c in rows[i]]
            # All Laurent units are powers of t. Clear them once per row.
            low=min(power for p,power in shifted)
            shiftedrow=vector(S.B,[p*S.B.gen(0)**(power-low) for p,power in shifted])
            lhs=shiftedrow*Tp
            factor=scales[i+1]*denT/(S.shift(scales[i])*S.t**low)
            num,den=factor.numerator(),factor.denominator()
            if any(a*den!=b*num for a,b in zip(lhs,rows[i+1])):raise ValueError('invalid semilinear orbit link %s'%i)
            return {'verified':True,'index':i}
        milestone(store,task,'orbit_link',{'index':i,'rows':saved[i:i+2],'transition':digest(list(map(str,S.T.list())))},link)
    def dependence():
        coefficients=[c*a for c,a in zip(R,scales)]
        den=lcm([c.denominator() for c in coefficients])
        out=sum((S.B(c*den)*row for c,row in zip(coefficients,rows)),vector(S.B,S.n))
        if out:raise ValueError('invalid exact polynomial orbit dependence')
        return {'verified':True}
    milestone(store,task,'orbit_dependence',{'R':list(map(str,R)),'rows':saved},dependence)
    return saved


def upper_endpoint_certificate(d,m,positive,negative):
    """Check the generic Newton-kernel upper-boundary lemma's premises.

    At center N and cutoff T=N+positive, upper terms have index
    j=T-i+h (1<=h<=i<=d). Thus j-N>=positive-d+1. If this
    exceeds m-1 and is >=0, B_j contains the zero factor at l=N,
    while every pole exponent N+b (0<=b<m) is strictly below j.
    The s^a denominator is a Laurent unit and introduces no pole.
    """
    if min(d,m,negative)<0 or positive!=d+m or negative!=d:
        raise ValueError('invalid endpoint shift bounds')
    F=PolynomialRing(QQ,names=('x','y')).fraction_field();x,y=F.gens()
    factor=x+1/x-y-1/y
    if factor!=(x-y)*(x*y-1)/(x*y) or factor(y=x)!=0:
        raise ValueError('Newton center-root identity failed')
    cases=[]
    for i in range(1,d+1):
        for h in range(1,i+1):
            gap=positive-i+h
            if gap<0 or any(gap-b<=0 for b in range(m)):
                raise ValueError('upper Newton zero meets a pole')
            cases.append({'backward_shift':i,'boundary_offset':h,'minimum_j_minus_center':gap,
                          'minimum_pole_gap':gap-m+1 if m else None})
    return {'lemma':'Newton product has its center root; all adjoint pole exponents are smaller',
            'center_minimum':negative+1,'cases':cases,'checked_integer_inequalities':True,
            'Newton_factorization_checked':True,'zero_factor':'x+x^-1-x-x^-1',
            'nonzero_pole_factors':'q^center*(q^(j-center)-q^b), j-center>b'}
