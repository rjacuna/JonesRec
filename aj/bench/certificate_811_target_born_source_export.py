"""Portable born22 coefficient leaves, pinned to Lean's literal Born11 matrix.

Run through memory_guard. The export verifies exact characteristic-zero
primitive identities and both endpoint contractions. It does not claim the
polynomial leaves or denominator guards have been checked by Lean.
"""
import hashlib,json,re,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,PolynomialRing,load,matrix,vector,lcm
from certificate_811_target_symbolic_source_rows import SourceFiber
from certificate_lean_original_readback import decode
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    bankpath=OUT/'actual_raw9_symbolic_born_source_rows_char0.sobj'
    bank=load(str(bankpath));owner=SourceFiber.retained();b=owner.born
    P=PolynomialRing(QQ,names=('v','N','Y'));F=P.fraction_field();v,N,Y=map(F,P.gens())
    def lift2(f):
        f=owner.F(f)
        def poly(g):return sum((QQ(c)*v**e[0]*N**e[1] for e,c in g.dict().items()),F(0))
        return poly(f.numerator())/poly(f.denominator())
    def lift(f):
        f=b.K(f)
        def poly(g):return sum((lift2(c)*Y**int(e) for e,c in g.dict().items()),F(0))
        return poly(f.numerator())/poly(f.denominator())
    def at(f):return F(f(v,N,N**2))
    def shift(f):return F(f(v,N,v**2*Y))
    def pack(f):
        f=F(f);num,den=P(f.numerator()),P(f.denominator())
        m=lcm([c.denominator() for g in (num,den) for c in g.coefficients()])
        def terms(g):return [[list(e),str(QQ(c*m).numerator())] for e,c in sorted(g.dict().items())]
        return dict(numerator=terms(num),denominator=terms(den))
    def unpack(d):
        def poly(ts):return P({tuple(e):QQ(c) for e,c in ts})
        return F(poly(d['numerator']))/F(poly(d['denominator']))
    original=ROOT/'lean/JonesRec/Holonomic/Born3SecondBinding811/Definitions.lean'
    raw=original.read_text();defs=dict(re.findall(r'^def (original(?:Numerator|Denominator)\d+) : Expr 3 := ([^\n]+)$',raw,re.M))
    def literal(expr):return sum((QQ(c)*v**e[0]*N**e[1]*Y**e[2] for e,c in decode(expr,3).items()),F(0))
    ratios=[literal(defs['originalNumerator'+str(i)])/literal(defs['originalDenominator'+str(i)]) for i in range(21)]
    selectors=[list(map(int,re.search(r'^def rowIds'+str(i)+r' : Fin 11 → Fin 21 := !\[([^\]]+)\]',raw,re.M)[1].split(','))) for i in range(11)]
    M=matrix(F,[[ratios[j] for j in row] for row in selectors])
    if M!=b.M.apply_map(lift):raise ArithmeticError('Lean original Born11 matrix differs from producer source')
    shapes=[F(1),Y,1/(Y-1/(v**4*N**2)),1/(Y-1/v**2),1/(Y-1/v**2)**2]
    records=[];replay=0;mutations=0
    for i,record in enumerate(bank['records']):
        primitive=vector(F,list(map(lift,record['primitive'])))
        c=vector(F,list(map(lift2,record['coefficient55'])))
        lower=vector(F,list(map(lift2,record['lower11'])))
        upper=vector(F,list(map(lift2,record['canonical_upper11'])))
        weight=vector(F,[sum((c[11*j+t]*shapes[j] for j in range(5)),F(0)) for t in range(11)])
        if primitive.apply_map(shift)*M-primitive!=weight:raise ArithmeticError('strict primitive identity failed')
        if primitive.apply_map(lambda f:F(f(v,N,1)))!=lower:raise ArithmeticError('lower face failed')
        if (primitive.apply_map(shift)*M).apply_map(at)!=upper:raise ArithmeticError('contracted terminal failed')
        packed=dict(kind=record['kind'],coefficient55=list(map(pack,c)),primitive11=list(map(pack,primitive)),lower11=list(map(pack,lower)),upper11=list(map(pack,upper)))
        pc=vector(F,list(map(unpack,packed['coefficient55'])))
        pp=vector(F,list(map(unpack,packed['primitive11'])))
        pl=vector(F,list(map(unpack,packed['lower11'])))
        pu=vector(F,list(map(unpack,packed['upper11'])))
        if (pc,pp,pl,pu)!=(c,primitive,lower,upper):raise ArithmeticError('portable readback changed coefficient')
        bad=vector(F,list(c));bad[0]+=1
        if vector(F,[sum((bad[11*j+t]*shapes[j] for j in range(5)),F(0)) for t in range(11)])==weight:raise ArithmeticError('coefficient mutation escaped')
        mutations+=1;replay+=11+11+11;records.append(packed)
    report=dict(status='exact_portable_born22_coefficient_leaves',variables=['v','N','Y'],source_rows=len(records),
        actual_matrix_coordinates_checked=121,portable_replay_coordinates=replay,coefficient_mutations_rejected=mutations,
        bank_sha256=hashlib.sha256(bankpath.read_bytes()).hexdigest(),lean_matrix_sha256=hashlib.sha256(original.read_bytes()).hexdigest(),
        lean_assembly='JonesRec.Holonomic.TargetClosureBornSource811.actual_serialized_primitive',
        coefficient_leaves_kernel_checked=False,denominator_guards_kernel_checked=False,records=records)
    dest=OUT/'actual_raw9_born22_portable_coefficient_leaves.json';dest.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps({k:value for k,value in report.items() if k!='records'}),flush=True)


if __name__=='__main__':main()
