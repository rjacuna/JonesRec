"""Kernel proof proposals for every distinct original phi0 denominator guard."""
import json,hashlib
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly,degrees
from certificate_811_target_born_dense_lean import emit,mass,M,P,I,fold,sub
ROOT=Path(__file__).resolve().parents[2]
def main():
    src=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_guard_factors.json';d=json.loads(src.read_text());factors=d['factors'];indices={key:i for i,key in enumerate(factors)};records=[];seen={};bindings=[]
    out=src.parent/'actual_saved_unit_phi0_denominator_manifest.json';dest=ROOT/'lean/JonesRec/Holonomic/SavedUnitPhi0Denominators811'
    if out.exists() or dest.exists():raise FileExistsError('preserve denominator export')
    def p(ts):return poly([[e+[0],c] for e,c in ts])
    def lean_product(xs):
        if not xs:return '((1:ℤ):K)'
        if len(xs)==1:return xs[0]
        mid=len(xs)//2;return '('+lean_product(xs[:mid])+' * '+lean_product(xs[mid:])+')'
    def nonzero_product(xs):
        if not xs:return '(by norm_num)'
        if len(xs)==1:return xs[0]
        mid=len(xs)//2;return '(mul_ne_zero '+nonzero_product(xs[:mid])+' '+nonzero_product(xs[mid:])+')'
    for r in d['denominators']:
        key=hashlib.sha256(json.dumps(r['polynomial']).encode()).hexdigest()
        if key not in seen:
            idx=len(seen);seen[key]=idx;ns=f'JonesRec.Holonomic.SavedUnitPhi0Denominators811.D{idx:02d}';den=p(r['polynomial']);unit=int(r['unit']);prod=M(I(unit),fold([P(p(factors[k]),e) for k,e in r['factors']],M,I(1)));expr=sub(prod,den)
            ds=degrees(expr);L=max(ds)+1;bits=max(1,mass(expr).bit_length());base=1<<bits;bound=bits*(1+sum(ds[i]*(L+1)**i for i in range(4)));assert bound<50000000
            text=['import JonesRec.Holonomic.SavedUnitPhi0FactorLiterals811','import JonesRec.Recon.PackedModularCircuit','import Mathlib.Tactic',f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000','set_option maxHeartbeats 3000000','set_option exponentiation.threshold 100000000',f'def denominator (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] {emit(den)}',f'def product (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] {emit(prod)}',f'def circuit : Recon.PolynomialCircuit.Expr 4 := {emit(expr)}','theorem checked (v N Z Y : K) : Recon.PolynomialCircuit.eval ![v,N,Z,Y] circuit = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound circuit {L} {base} [{base}] 0 (by decide) ![v,N,Z,Y]','theorem factorization (v N Z : K) : denominator v N Z = product v N Z := by','  have h := checked v N Z (1:K)','  change product v N Z + (((-1:ℤ):K))*denominator v N Z = 0 at h','  linear_combination -h','theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)','    (n k : ℕ) (hk : k<n) : denominator v (v^n) ((v^k)^2) ≠ 0 := by','  rw [factorization]']
            terms=[f'(SavedUnitPhi0FactorLiterals811.literal v (v^n) ((v^k)^2) {indices[k]})^{e}' for k,e in r['factors']]
            nz=[f'(pow_ne_zero {e} (SavedUnitPhi0FactorLiterals811.actual_literal_ne v hv n k hk {indices[k]}))' for k,e in r['factors']]
            text += [f'  change (({unit}:ℤ):K) * {lean_product(terms)} ≠ 0',f'  exact mul_ne_zero (by norm_num) {nonzero_product(nz)}','#print axioms checked','#print axioms actual_denominator_ne','end',f'end {ns}']
            f=ROOT/'lean'/Path(*ns.split('.')).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text('\n'.join(text)+'\n')
            records.append({'module':ns,'source':str(f.relative_to(ROOT)),'source_sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'polynomial_sha256':key,'packed_bits_bound':bound})
        bindings.append({'coordinate':r['coordinate'],'operand':r['operand'],'denominator_module':records[seen[key]]['module']})
    out.write_text(json.dumps({'input':{'path':str(src.relative_to(ROOT)),'sha256':hashlib.sha256(src.read_bytes()).hexdigest()},'modules':records,'bindings':bindings,'literal_bindings':len(bindings),'kernel_checked':False,'actual_source_semantics':False},indent=2)+'\n');print(len(records),'denominator proofs cover',len(bindings),'occurrences')
if __name__=='__main__':main()
