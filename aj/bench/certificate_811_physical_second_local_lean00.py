"""Render the pinned coordinate00 reduced-DAG kernel pilot, without source axioms."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
ARTIFACT=ROOT/'out/holonomic_source/parallel_811/actual_physical_e0_second_local_coordinate00.json'
PIN='2fe25644bc59ef54538563b2a31f1f2b0527546d92f4d7a7717b0f8a0656ab0f'
DEST=ROOT/'lean/JonesRec/Holonomic'


def balanced(xs,operator):
    if not xs:return '0' if operator=='+' else '1'
    if len(xs)==1:return xs[0]
    half=len(xs)//2
    return '('+balanced(xs[:half],operator)+operator+balanced(xs[half:],operator)+')'


def polynomial(rows):
    terms=[]
    for ex,a,b in rows:
        if b!='1':raise ValueError('integer kernel pilot requires literal integer coefficients')
        coefficient=int(a);factors=[]
        if coefficient!=1 or not any(ex):factors.append(f'({coefficient} : K)')
        for v,n in zip(['v','N','Y','Z'],ex):
            if n:factors.append(v if n==1 else f'{v}^{n}')
        terms.append('*'.join(factors))
    return balanced(terms,'+')


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--check',action='store_true')
    args=ap.parse_args();raw=ARTIFACT.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError('coordinate00 immutable source changed')
    data=json.loads(raw)
    if len(data['polynomial_catalog'])!=20 or len(data['rational_circuit_nodes'])!=9:
        raise ValueError('unexpected pilot topology')
    files={}
    head=f'/-! Generated from exact coordinate00 SHA256 {PIN}.\nOriginal v,N,Y,Z order and every signed integer coefficient are retained. -/\n'
    s='import Mathlib.Data.Fin.VecNotation\nimport Mathlib.Tactic.Ring\n\n'+head
    s+='namespace JonesRec.Holonomic.PhysicalSecondLocal00Data811\nnoncomputable section\nvariable {K : Type*} [Field K]\n'
    for i,rows in enumerate(data['polynomial_catalog']):
        s+=f'\ndef p{i} (v N Y Z : K) : K := {polynomial(rows)}\n'
    s+='''
def originalNodes (v N Y Z : K) : Fin 9 → K :=
  ![0,1,p2 v N Y Z/p3 v N Y Z,p5 v N Y Z/p6 v N Y Z,
    p1 v N Y Z/p1 v N Y Z,(p5 v N Y Z/p6 v N Y Z)*(p1 v N Y Z/p1 v N Y Z),
    p8 v N Y Z/p9 v N Y Z,p11 v N Y Z/p12 v N Y Z,
    (p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z)]

structure OriginalRegular (v N Y Z : K) : Prop where
  leaf2 : p3 v N Y Z ≠ 0
  leaf3 : p6 v N Y Z ≠ 0
  leaf4 : p1 v N Y Z ≠ 0
  leaf6 : p9 v N Y Z ≠ 0
  leaf7 : p12 v N Y Z ≠ 0

def finalNumerators (v N Y Z : K) : Fin 3 → K := ![p5 v N Y Z,p8 v N Y Z,-p2 v N Y Z]
def finalDenominators (v N Y Z : K) : Fin 3 → K := ![p6 v N Y Z,p14 v N Y Z,p3 v N Y Z]
def finalQuotients (v N Y Z : K) : Fin 3 → K := ![p12 v N Y Z,1,p11 v N Y Z]
end
end JonesRec.Holonomic.PhysicalSecondLocal00Data811
'''
    files['PhysicalSecondLocal00Data811.lean']=s
    s='import JonesRec.Holonomic.PhysicalSecondLocal00Data811\n\n'+head
    s+='namespace JonesRec.Holonomic.PhysicalSecondLocal00Polynomial811\nopen PhysicalSecondLocal00Data811\nvariable {K : Type*} [Field K]\n'
    leaves=[('node8_num','p8 v N Y Z*p11 v N Y Z = p8 v N Y Z*p11 v N Y Z',[8,11]),
        ('node8_den','p9 v N Y Z*p12 v N Y Z = p14 v N Y Z*p11 v N Y Z',[9,12,14,11]),
        ('common0','p6 v N Y Z*p12 v N Y Z = p14 v N Y Z',[6,12,14]),
        ('common1','p14 v N Y Z*1 = p14 v N Y Z',[14]),
        ('common2','p3 v N Y Z*p11 v N Y Z = p14 v N Y Z',[3,11,14]),
        ('cleared_sum','p5 v N Y Z*p12 v N Y Z+p8 v N Y Z*1+(-p2 v N Y Z)*p11 v N Y Z = 0',[5,12,8,2,11])]
    for i in [3,6,9,12]:
        recipe=next(g['exact_signed_factor_recipe'] for g in data['original_guard_inventory'] if g['polynomial']==i)
        factors=[]
        for f,m in recipe['factors']:
            expr=polynomial(data['named_denominator_factor_catalog'][f])
            factors.append('('+expr+')' if m==1 else '('+expr+f')^{m}')
        leaves.append((f'factor{i}',f'p{i} v N Y Z = '+balanced(factors,'*'),[i]))
    for name,statement,indices in leaves:
        names=','.join('p'+str(i) for i in indices)
        s+=f'\ntheorem {name} (v N Y Z : K) : {statement} := by\n  unfold {" ".join("p"+str(i) for i in indices)}\n  ring\n'
        s+=f'\n#print axioms {name}\n'
    s+='end JonesRec.Holonomic.PhysicalSecondLocal00Polynomial811\n'
    files['PhysicalSecondLocal00Polynomial811.lean']=s
    files['PhysicalSecondLocal00Guards811.lean']='''import JonesRec.Holonomic.PhysicalSecondLocal00Polynomial811
import JonesRec.Ore.Germ
import Mathlib.Tactic.LinearCombination

namespace JonesRec.Holonomic.PhysicalSecondLocal00Guards811
open PhysicalSecondLocal00Data811 PhysicalSecondLocal00Polynomial811
variable {K : Type*} [Field K]

private theorem positive_pow_plus (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    v^m+1 ≠ 0 := by
  intro h
  have he : v^m = -1 := by linear_combination h
  have ht : v^(m*2)=1 := by rw [pow_mul,he]; ring
  exact Ore.QGeneric.pow_ne_one (q:=v) (m*2) (by omega) ht

/-- All original atoms of this literal circuit, including both shape poles.
No final denominator is used to establish an original guard. -/
theorem original_regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    OriginalRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hn : v^n ≠ 0 := pow_ne_zero _ hv
  have hm : v^2*v^n-1 ≠ 0 := by
    rw [← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (2+n) (by omega))
  have hp : v^2*v^n+1 ≠ 0 := by
    rw [← pow_add]
    exact positive_pow_plus v (2+n) (by omega)
  have hz : v^4*(v^n)^2*(v^k3)^2-1 ≠ 0 := by
    convert sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (4+n*2+k3*2) (by omega)) using 1 <;>
      simp [pow_add,pow_mul,mul_assoc]
  have hy : v^4*(v^n)^2*(v^k2)^2-1 ≠ 0 := by
    convert sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one (q:=v) (4+n*2+k2*2) (by omega)) using 1 <;>
      simp [pow_add,pow_mul,mul_assoc]
  have hm' : -1+v^2*v^n ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using hm
  have hp' : 1+v^2*v^n ≠ 0 := by simpa [add_comm] using hp
  have hz' : -1+v^4*(v^n)^2*(v^k3)^2 ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using hz
  have hy' : -1+v^4*(v^n)^2*(v^k2)^2 ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using hy
  constructor
  · rw [factor3]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (pow_ne_zero _ hv) hm'))
      (mul_ne_zero hp' (mul_ne_zero hz' hy'))
  · rw [factor6]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hv))
      (mul_ne_zero hm' (mul_ne_zero hp' hz'))
  · simp [p1]
  · rw [factor9]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hv))
      (mul_ne_zero hm' (mul_ne_zero hp' hz'))
  · simpa [p12] using hy'

#print axioms original_regular_at
end JonesRec.Holonomic.PhysicalSecondLocal00Guards811
'''
    files['PhysicalSecondLocal00Assembly811.lean']='''import JonesRec.Holonomic.PhysicalSecondLocal00Guards811
import JonesRec.Holonomic.PhysicalSecondLocalRational
import Mathlib.Tactic.FinCases

namespace JonesRec.Holonomic.PhysicalSecondLocal00Assembly811
open PhysicalSecondLocal00Data811 PhysicalSecondLocal00Polynomial811
open scoped BigOperators
variable {K : Type*} [Field K]

/-- Per-node cancellation proves the common denominator regular from the
two original leaf denominators, retaining the original evaluation domain. -/
theorem node8_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    (p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z) =
      p8 v N Y Z/p14 v N Y Z ∧ p14 v N Y Z ≠ 0 :=
  PhysicalSecondLocalRational.multiply_reduced _ _ _ _ _ _ _ h.leaf6 h.leaf7
    (node8_num v N Y Z) (node8_den v N Y Z)

/-- The exact original coordinate00 coefficient identity; no source transport
or source vanishing is an input. This class covers literal coordinates0,1,16,17. -/
theorem literal_coefficient (v N Y Z : K) (h : OriginalRegular v N Y Z) :
    p2 v N Y Z/p3 v N Y Z =
      (p5 v N Y Z/p6 v N Y Z)*(p1 v N Y Z/p1 v N Y Z)+
      (p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z) := by
  have hr := node8_reduced v N Y Z h
  have hb (i : Fin 3) : finalDenominators v N Y Z i ≠ 0 := by
    fin_cases i
    · exact h.leaf3
    · exact hr.2
    · exact h.leaf2
  have hc (i : Fin 3) : finalDenominators v N Y Z i*finalQuotients v N Y Z i = p14 v N Y Z := by
    fin_cases i
    · exact common0 v N Y Z
    · exact common1 v N Y Z
    · exact common2 v N Y Z
  have hs := FirstFluxCommonDenominator.finite_sum
    (finalNumerators v N Y Z) (finalDenominators v N Y Z) (finalQuotients v N Y Z)
    (p14 v N Y Z) hb hr.2 hc
  have hzero : (∑ i : Fin 3, finalNumerators v N Y Z i*finalQuotients v N Y Z i)=0 := by
    simpa [finalNumerators,finalQuotients,Fin.sum_univ_succ,add_assoc] using cleared_sum v N Y Z
  rw [hzero,zero_div] at hs
  have hz : p5 v N Y Z/p6 v N Y Z+p8 v N Y Z/p14 v N Y Z-p2 v N Y Z/p3 v N Y Z=0 := by
    simpa [finalNumerators,finalDenominators,finalQuotients,Fin.sum_univ_succ,
      add_assoc,neg_div,sub_eq_add_neg] using hs
  rw [hr.1]
  simp only [p1,div_self one_ne_zero,mul_one]
  linear_combination -hz

theorem literal_coefficient_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    p2 v (v^n) ((v^k2)^2) ((v^k3)^2)/p3 v (v^n) ((v^k2)^2) ((v^k3)^2) =
      (p5 v (v^n) ((v^k2)^2) ((v^k3)^2)/p6 v (v^n) ((v^k2)^2) ((v^k3)^2))*
        (p1 v (v^n) ((v^k2)^2) ((v^k3)^2)/p1 v (v^n) ((v^k2)^2) ((v^k3)^2))+
      (p8 v (v^n) ((v^k2)^2) ((v^k3)^2)/p9 v (v^n) ((v^k2)^2) ((v^k3)^2))*
        (p11 v (v^n) ((v^k2)^2) ((v^k3)^2)/p12 v (v^n) ((v^k2)^2) ((v^k3)^2)) :=
  literal_coefficient _ _ _ _ (PhysicalSecondLocal00Guards811.original_regular_at v n k2 k3)

#print axioms node8_reduced
#print axioms literal_coefficient
#print axioms literal_coefficient_at
end JonesRec.Holonomic.PhysicalSecondLocal00Assembly811
'''
    for name,content in files.items():
        path=DEST/name
        if args.check:
            if path.read_text()!=content:raise ValueError('kernel pilot differs from pinned renderer: '+name)
        else:path.write_text(content)
    print(json.dumps(dict(pinned_source=PIN,rendered_paths=[str(DEST/n) for n in files],byte_regeneration=args.check)),flush=True)


if __name__=='__main__':main()
