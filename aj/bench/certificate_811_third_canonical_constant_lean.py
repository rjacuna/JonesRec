"""Constant coefficient gate without first expanding the four-variable cross.

Retains original source product recipes and proves the actual coefficient link
with RationalCircuitConstant.cross_coefficient, not a supplied identity premise.
"""
import hashlib,json
from pathlib import Path
from certificate_811_target_born_dense_lean import I,V,A,M,P,sub,fold,portable,emit
from certificate_811_third_canonical_leaf_lean import frac
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def add(a,b):return b if a==I(0) else a if b==I(0) else A(a,b)
def mul(a,b):return I(0) if a==I(0) or b==I(0) else M(a,b)
def power(a,n):return I(1) if not n else I(0) if a==I(0) else P(a,n)
def fraction(e):
    t=e[0]
    if t=='int':return e,I(1)
    if t=='var':return (I(0) if e[1]==3 else e),I(1)
    if t=='inv':a,b=fraction(e[1]);return b,a
    if t=='pow':a,b=fraction(e[1]);return power(a,e[2]),power(b,e[2])
    a,b=fraction(e[1]);c,d=fraction(e[2])
    if t=='add':return add(mul(a,d),mul(c,b)),mul(b,d)
    if t=='mul':return mul(a,c),mul(b,d)
    raise ValueError(t)
def main():
    source=OUT/'actual_integrated_third_canonical_selected_gate_0_1.json'
    r=json.loads(source.read_text())['records'][0]['coordinates'][0]
    left=sub(fold([M(frac(a),frac(b)) for a,b in r['left_product_recipe']],A,I(0)),fold([M(frac(a),frac(b)) for a,b in r['reduced_product_recipe']],A,I(0)))
    right=fold([M(portable(a),frac(b)) for key in ['canonical_linear_recipe','canonical_zero_recipe'] for a,b in r[key]],A,I(0))
    data=ROOT/'lean/JonesRec/Holonomic/ThirdSourceCanonicalCoefficient811/R0C0/Data.lean'
    data_text=data.read_text()
    assert 'def left : Recon.RationalCircuit.Expr 4 := '+emit(left)+'\n' in data_text
    assert 'def right : Recon.RationalCircuit.Expr 4 := '+emit(right)+'\n' in data_text
    a,b=fraction(left);c,d=fraction(right);cross=add(mul(a,d),mul(I(-1),mul(c,b)))
    assert cross==I(0), 'Nontrivial constant requires an arithmetic packet'
    ns='JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.R0C0'
    path=ROOT/'lean/JonesRec/Holonomic/ThirdSourceCanonicalCoefficient811/R0C0/Coeff0.lean'
    lines=['import JonesRec.Recon.RationalCircuitConstant','import '+ns+'.Data','namespace '+ns,'open Recon.RationalCircuit','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000','set_option maxHeartbeats 3000000',f'def C0 : Recon.PolynomialCircuit.Expr 3 := {emit(cross)}','theorem coefficient0_link : Recon.RationalCircuitConstant.cross left right=C0 := by rfl','theorem actual_coefficient0_zero (v N Z : K) :','    (Recon.PolynomialCircuitSplit.splitPolynomial ![v,N,Z] (cross left right)).coeff 0=0 := by','  rw [←Recon.RationalCircuitConstant.cross_coefficient,coefficient0_link]','  simp [C0,Recon.PolynomialCircuit.eval]','#print axioms actual_coefficient0_zero','end','end '+ns]
    path.write_text('\n'.join(lines)+'\n')
    report=dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),data_sha256=hashlib.sha256(data.read_bytes()).hexdigest(),source_literals_readback=True,source_recipe_count=sum(len(r[k]) for k in ['left_product_recipe','reduced_product_recipe','canonical_linear_recipe','canonical_zero_recipe']),constant_literal_zero=True,gate_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),kernel_checked=False,actual_matrix_binding_complete=False)
    (OUT/'actual_integrated_third_canonical_R0C0_constant_export.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
