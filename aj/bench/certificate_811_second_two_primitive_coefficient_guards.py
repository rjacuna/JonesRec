"""Exact sparse factor replay and Lean guards for every common coefficient denominator."""
import hashlib,json,math,sys
from pathlib import Path
from fractions import Fraction
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
DEST=ROOT/'lean/JonesRec/Holonomic/SecondSourceTwoPrimitiveCoefficientGuards811.lean'

def divide(a,b):
    q={};r=dict(a);lead=max(b);bc=b[lead]
    while r:
        e=max(r)
        if any(x<y for x,y in zip(e,lead)):return None
        d=tuple(x-y for x,y in zip(e,lead));c=r[e]/bc;q[d]=q.get(d,0)+c
        for f,v in b.items():
            t=tuple(x+y for x,y in zip(f,d));r[t]=r.get(t,0)-c*v
            if not r[t]:del r[t]
    return q

def fold(xs,op,unit):
    if not xs:return unit
    if len(xs)==1:return xs[0]
    m=len(xs)//2;return f'(.{op} {fold(xs[:m],op,unit)} {fold(xs[m:],op,unit)})'
def expr(ts):
    return fold([fold([f'(.int ({int(c)}))']+[f'(.pow (.var {i}) {n})' for i,n in enumerate(e) if n],'mul','(.int 1)') for e,c in ts],'add','(.int 0)')

def main():
    bank=json.loads((OUT/'actual_integrated_second_two_primitive.json').read_text())
    inv=json.loads((OUT/'actual_raw9_complete_source_denominator_inventory.json').read_text())
    atoms=[{tuple(e):Fraction(c)/Fraction(d) for e,c,d in x['literal_terms']} for x in inv['atoms']]
    den=set()
    for rec in bank['records']:
        for role in ['weight','original_connection']:
            for k in ['numerator','denominator']:
                for c in rec[role][k]:den.add(tuple((tuple(e),int(n)) for e,n in c['denominator']))
        den.add(tuple((tuple(e),int(n)) for e,n in rec['upper']['denominator']))
    lines=['import JonesRec.Holonomic.TargetClosureSourceDenominators811.Atoms',
        'namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveCoefficientGuards811',
        'open Recon.PolynomialCircuit TargetClosureKernelGuards811','noncomputable section',
        'variable {K : Type*} [Field K] [Algebra ℚ K]',
        'set_option maxHeartbeats 3000000','set_option maxRecDepth 100000']
    report=[]
    for i,ts in enumerate(sorted(den)):
        zset={e[2] for e,c in ts}
        if len(zset)!=1:raise ArithmeticError('A mixed Z denominator needs another guard')
        z=next(iter(zset));a={e[:2]:Fraction(c) for e,c in ts};mult=[]
        for j,b in enumerate(atoms):
            k=0
            while (q:=divide(a,b)) is not None:a=q;k+=1
            if k:mult.append((j,k))
        if set(a)!={(0,0)}:raise ArithmeticError('Unrecognized denominator atom: '+str(a))
        unit=a[(0,0)]
        if unit.denominator!=1:raise ArithmeticError('Nonintegral factor unit')
        factors=[f'({int(unit)} : K)']+[f'(eval ![v,N,Z] TargetClosureSourceDenominators811.P{j})^{k}' for j,k in mult]+[f'Z^{z}']
        product='*'.join(factors)
        proofs=[f'(by norm_num : ({int(unit)} : K) ≠ 0)']+[f'(pow_ne_zero {k} (TargetClosureSourceDenominators811.P{j}_ne v N Z h))' for j,k in mult]+[f'(pow_ne_zero {z} hZ)']
        hp=proofs[0]
        for pr in proofs[1:]:hp=f'(mul_ne_zero {hp} {pr})'
        unfold=','.join(['Den'+str(i),'eval']+[f'TargetClosureSourceDenominators811.P{j}' for j,k in mult])
        lines += [f'def Den{i} : Expr 3 := {expr(ts)}',f'theorem Den{i}_ne (v N Z : K) (h : SourceRegular v N) (hZ : Z ≠ 0) :',f'    eval ![v,N,Z] Den{i} ≠ 0 := by',f'  have he : eval ![v,N,Z] Den{i}={product} := by',f'    simp [{unfold}] <;> ring',f'  rw [he]',f'  exact {hp}']
        report.append(dict(index=i,terms=[[list(e),str(c)] for e,c in ts],Z_power=z,unit=str(unit),atom_multiplicities=mult))
    lines+=['end','end JonesRec.Holonomic.SecondSourceTwoPrimitiveCoefficientGuards811']
    DEST.write_text('\n'.join(lines)+'\n')
    (OUT/'actual_integrated_second_two_primitive_coefficient_guard_export.json').write_text(json.dumps(dict(status='exact_denominator_factor_replay',input_sha256=hashlib.sha256((OUT/'actual_integrated_second_two_primitive.json').read_bytes()).hexdigest(),source_inventory_sha256=hashlib.sha256((OUT/'actual_raw9_complete_source_denominator_inventory.json').read_bytes()).hexdigest(),denominators=report,kernel_checked=False),indent=2)+'\n')
    print(json.dumps(dict(denominators=len(report),all_Z_dependence_monomial=True,unknown_factors=0)),flush=True)

if __name__=='__main__':main()
