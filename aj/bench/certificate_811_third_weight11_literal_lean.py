"""Export original R20C11 auxiliary scalars with exact kernel factor bindings."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
    path=OUT/'actual_integrated_third_core_eliminator_families.json'
    if hashlib.sha256(path.read_bytes()).hexdigest()!='b5bc2bee947bd0fc87916336fce5b3e5cb35d969b64b4bcf749f3e5d2ad9036a':raise ArithmeticError('original bank changed')
    row=json.loads(path.read_text())['rows'][20]
    def polynomial(ts):
        parts=[]
        for ex,c in ts:
            c=int(c);factors=[]
            if c!=1:factors.append(f'({c})')
            for name,k in zip(['v','N','Z'],ex):
                if k:factors.append(name if k==1 else f'{name}^{k}')
            parts.append('*'.join(factors) if factors else '1')
        return '('+' + '.join(parts)+')' if parts else '(0)'
    ns='JonesRec.Holonomic.ThirdSourceTensorWeightLiteral811'
    lines=['import JonesRec.Holonomic.ThirdSourceTensorWeightPilot811',f'namespace {ns}','open ThirdSourceTensorWeightPilot811','noncomputable section','variable {K : Type*} [Field K]']
    for role,index,label in [('selected',36,'selected'),('zero',11,'zero')]:
        c=dict(row[role])[index]
        lines += [f'def {label}Numerator (v N Z : K) : K := {polynomial(c["numerator"])}',f'def {label}Denominator (v N Z : K) : K := {polynomial(c["denominator"])}',f'def literal{label.capitalize()} (v N Z : K) : K := {label}Numerator v N Z/{label}Denominator v N Z']
    lines += ['''theorem literal_selected_binding (v N Z : K) : literalSelected v N Z = selectedCoefficient20_11 v N Z := by
  unfold literalSelected selectedNumerator selectedDenominator selectedCoefficient20_11 normalizedB0
  rw [div_mul_eq_mul_div,div_div]
  congr 1 <;> ring

theorem zero_denominator_factor (v N Z : K) : zeroDenominator v N Z =
    (v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1)*(v^4*N^2-1) := by
  unfold zeroDenominator
  ring

theorem literal_zero_binding (v N Z : K) (h : ThirdSourceIndex811.Regular v N 1 Z)
    (hColor2 : v^4*N^2-1 ≠ 0) : literalZero v N Z = zeroCoefficient20_11 v N Z := by
  have hd : zeroDenominator v N Z ≠ 0 := by
    rw [zero_denominator_factor]
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.self | exact h.interior | exact h.color3 | exact hColor2
  have hn : (v^2*N^2*(v^2*Z-1)^2*(N^2-Z)*(v^6*N^4-1))*(v^4*N^2-1) ≠ 0 := by
    repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact h.v_ne | exact h.N_ne | exact h.self | exact h.interior | exact h.color3 | exact hColor2
  unfold literalZero zeroCoefficient20_11 normalizedB0
  rw [div_mul_eq_mul_div,div_div]
  apply (div_eq_div_iff hd hn).2
  unfold zeroNumerator zeroDenominator
  ring

theorem original_coefficient20_11 (v N Y Z : K)
    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hColor2 : v^4*N^2-1 ≠ 0) :
    literalSelected v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 36 11 +
      literalZero v N Z * ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 11 11 =
        ThirdSourceTensorNodeAffine811.b0 v N Z := by
  rw [literal_selected_binding,literal_zero_binding v N Z hOuter hColor2]
  exact actual_coefficient20_11 v N Y Z hOuter hMoment hY hColor2

#print axioms literal_selected_binding
#print axioms literal_zero_binding
#print axioms original_coefficient20_11''','end',f'end {ns}']
    dest=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorWeightLiteral811.lean';dest.write_text('\n'.join(lines)+'\n')
    print(json.dumps(dict(path=str(dest),source_sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),kernel_checked=False)))
if __name__=='__main__':main()
