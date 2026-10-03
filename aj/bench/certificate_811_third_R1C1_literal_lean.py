"""Export exact original scalar coefficients with factored kernel bindings."""
import json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
    p=OUT/'actual_integrated_third_core_eliminator_families.json'
    if hashlib.sha256(p.read_bytes()).hexdigest()!='b5bc2bee947bd0fc87916336fce5b3e5cb35d969b64b4bcf749f3e5d2ad9036a':raise ArithmeticError('original bank changed')
    x=json.loads(p.read_text())['rows'][1]
    def polynomial(ts):
        parts=[]
        for ex,c in ts:
            c=int(c);factors=[]
            if c!=1:factors.append(f'({c})')
            for name,k in zip(['v','N','Z'],ex):
                if k:factors.append(name if k==1 else f'{name}^{k}')
            parts.append('*'.join(factors) if factors else '1')
        return '('+' + '.join(parts)+')' if parts else '(0)'
    ns='JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811'
    lines=['import JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811',f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]']
    for role,index,actual in [('selected',6,'selectedCoefficient6'),('selected',28,'selectedCoefficient28'),('zero',2,'zeroCoefficient2')]:
        coef=dict(x[role])[index];name='literal_'+actual
        lines += [f'def {name} (v N Z : K) : K := {polynomial(coef["numerator"])}/{polynomial(coef["denominator"])}',f'theorem {name}_binding (v N Z : K) : {name} v N Z = {actual} v N Z := by',f'  unfold {name} {actual}', '  congr 1 <;> ring',f'#print axioms {name}_binding']
    lines += [
        'theorem original_coefficient1_1 (v N Y Z : K)',
        '    (hOuter : ThirdSourceIndex811.Regular v N 1 Z)',
        '    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)',
        '    (hColor1 : v^2*N^2-1 ≠ 0) :',
        '    literal_selectedCoefficient6 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 6 1 +',
        '      literal_selectedCoefficient28 v N Z * ThirdSourceTensorSelectedBinding811.coreSelected v N Y 28 1 +',
        '      literal_zeroCoefficient2 v N Z * ThirdSourceTensorCanonicalBinding811.coreWeight 1 v N Y Z 2 1 = 0 := by',
        '  rw [literal_selectedCoefficient6_binding,literal_selectedCoefficient28_binding,literal_zeroCoefficient2_binding]',
        '  exact actual_coefficient1_1 v N Y Z hOuter hMoment hY hColor1',
        '#print axioms original_coefficient1_1',
        'end',f'end {ns}']
    dest=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorR1C1Literal811.lean';dest.write_text('\n'.join(lines)+'\n')
    print(json.dumps(dict(path=str(dest),original_packet_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),source_sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),coefficients=3,kernel_checked=False)))
if __name__=='__main__':main()
