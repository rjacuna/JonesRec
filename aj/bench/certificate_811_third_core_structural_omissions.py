"""Bind every omitted recipe term to a conservative actual matrix support.

Only finite incidence/serialized coefficient comparisons: no sampled zeros.
"""
import hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
    source=OUT/'actual_integrated_third_core_eliminator_families.json'
    if hashlib.sha256(source.read_bytes()).hexdigest() != 'b5bc2bee947bd0fc87916336fce5b3e5cb35d969b64b4bcf749f3e5d2ad9036a':
        raise ArithmeticError('immutable original coefficient packet changed')
    packet=json.loads(source.read_text())
    support_source=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorScalarSupport811.lean'
    text=support_source.read_text().split('def scalarSupport',1)[1].split('set_option',1)[0]
    values=re.findall(r'\b(true|false)\b',text)
    if len(values)!=121:raise ArithmeticError('actual support literal changed')
    mask=[[x=='true' for x in values[11*i:11*i+11]] for i in range(11)]
    keep=[0,2,8,10,12,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,50,52,53,54,55,56,57,58,60,62,64,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87]
    selected_source=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorSelectedBinding811.lean'
    keep_literal=selected_source.read_text().split('def originalKeep65',1)[1].split('def coreCoordinates',1)[0]
    actual_keep=[int(x) for x in keep_literal.split('![',1)[1].split(']',1)[0].split(',')]
    if keep != actual_keep:raise ArithmeticError('actual original selector ordering changed')
    def canonical(r,s):return r==s or (not(r%2==1 and s%2==0) and mask[r//2][s//2])
    omitted=[];retained=0
    for ri,row in enumerate(packet['rows']):
        for record in row['coordinates']:
            s=record['column']
            for role in ['selected','linear','zero']:
                expected=[]
                for r,c in row[role]:
                    live=(keep[r]%22==s) if role=='selected' else canonical(r,s)
                    if live:expected.append((r,c))
                    else:omitted.append(dict(family=ri,column=s,role=role,source_index=r))
                actual=record[role+'_recipe']
                if len(expected)!=len(actual) or any(c!=a for (r,c),(a,b) in zip(expected,actual)):
                    raise ArithmeticError(('structural support does not bind original recipe',ri,s,role))
                retained+=len(expected)
    canonical_pairs=sorted({(x['source_index'],x['column']) for x in omitted if x['role']!='selected'})
    selected_pairs=sorted({(x['source_index'],x['column']) for x in omitted if x['role']=='selected'})
    ns='JonesRec.Holonomic.ThirdSourceTensorStructuralOmissions811'
    def pairs(xs):return '['+','.join(f'({r},{s})' for r,s in xs)+']'
    body=f'''import JonesRec.Holonomic.ThirdSourceTensorSparseCanonical811
namespace {ns}
open ThirdSourceTensorCanonicalBinding811 ThirdSourceTensorSelectedBinding811
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
def canonicalOmissions : List (Fin 22 × Fin 22) := {pairs(canonical_pairs)}
def selectedOmissions : List (Fin 65 × Fin 22) := {pairs(selected_pairs)}
theorem canonical_mask_false : canonicalOmissions.all (fun p => !coreSupport p.1 p.2) = true := by decide
theorem selected_mask_false : selectedOmissions.all (fun p => !selectedSupport p.1 p.2) = true := by decide
theorem canonical_omitted_zero {{K : Type*}} [Field K] (kind : Fin 2) (v N Y Z : K)
    (r s : Fin 22) (h : (r,s) ∈ canonicalOmissions) : coreWeight kind v N Y Z r s = 0 := by
  have hb := List.all_eq_true.mp canonical_mask_false (r,s) h
  exact coreWeight_zero_of_coreSupport kind v N Y Z r s (by simpa using hb)
theorem selected_omitted_zero {{K : Type*}} [Field K] (v N Y : K)
    (r : Fin 65) (s : Fin 22) (h : (r,s) ∈ selectedOmissions) : coreSelected v N Y r s = 0 := by
  have hb := List.all_eq_true.mp selected_mask_false (r,s) h
  have he : s ≠ (coreCoordinates r).2 := by simpa [selectedSupport] using hb
  simp [coreSelected,he]
#print axioms canonical_mask_false
#print axioms selected_mask_false
#print axioms canonical_omitted_zero
#print axioms selected_omitted_zero
end {ns}
'''
    dest=ROOT/'lean/JonesRec/Holonomic/ThirdSourceTensorStructuralOmissions811.lean';dest.write_text(body)
    report=dict(schema='811.actual.recipe.structural.omissions.v1',packet_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),support_source_sha256=hashlib.sha256(support_source.read_bytes()).hexdigest(),selected_source_sha256=hashlib.sha256(selected_source.read_bytes()).hexdigest(),canonical_omitted_occurrences=sum(x['role']!='selected' for x in omitted),selected_omitted_occurrences=sum(x['role']=='selected' for x in omitted),canonical_unique_pairs=len(canonical_pairs),selected_unique_pairs=len(selected_pairs),retained_recipe_pairs_replayed=retained,omitted=omitted,lean_source_sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),kernel_checked=False,ann_all_proved=False)
    path=OUT/'actual_integrated_third_core_structural_omissions.json';path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='omitted'}))
if __name__=='__main__':main()
