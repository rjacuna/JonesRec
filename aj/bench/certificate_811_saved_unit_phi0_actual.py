"""Discharge all nontrivial literal fraction guards on the actual strict domain."""
import json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def main():
 base=ROOT/'out/holonomic_source/parallel_811';rows=json.loads((base/'actual_saved_unit_phi0_binding_packet.json').read_text())['rows'];ds=json.loads((base/'actual_saved_unit_phi0_denominator_manifest.json').read_text());lookup={(tuple(x['coordinate']),x['operand']):x['denominator_module'] for x in ds['bindings']};records=[]
 out=base/'actual_saved_unit_phi0_domain_manifest.json'
 if out.exists():raise FileExistsError(out)
 for r in rows:
  active=[k for k in ['basis','unit','residue'] if r[k]['numerator']]
  if len(active)<2:continue
  tag=f'C{r["channel"]}{r["role"].title()}{r["index"]:02d}';lit='JonesRec.Holonomic.SavedUnitPhi0All811.'+tag+'.Actual';ns='JonesRec.Holonomic.SavedUnitPhi0Actual811.'+tag;coord=(r['channel'],r['role'],r['index']);den=[lookup[(coord,k)] for k in ['original']+active]
  lines=['import '+m for m in sorted(set([lit]+den))]+[f'namespace {ns}',f'open {lit}','noncomputable section','variable {K : Type*} [Field K] [Algebra ℚ K]','set_option maxRecDepth 100000','set_option maxHeartbeats 1000000','theorem actual_coefficient (v : K) (hv : Transcendental ℚ v) (n k : ℕ) (hk : k<n) :','    originalNum v (v^n) ((v^k)^2) / originalDen v (v^n) ((v^k)^2) =','      leftNum v (v^n) ((v^k)^2) / leftDen v (v^n) ((v^k)^2) +','      rightNum v (v^n) ((v^k)^2) / rightDen v (v^n) ((v^k)^2) := by','  apply coefficient_binding']
  for d in den:lines += [f'  · change {d}.denominator v (v^n) ((v^k)^2) ≠ 0',f'    exact {d}.actual_denominator_ne v hv n k hk']
  lines+=['#print axioms actual_coefficient','end',f'end {ns}'];p=ROOT/'lean'/Path(*ns.split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True)
  if p.exists():raise FileExistsError(p)
  p.write_text('\n'.join(lines)+'\n');records.append({'module':ns,'source':str(p.relative_to(ROOT)),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'coordinate':list(coord)})
 out.write_text(json.dumps({'modules':records,'literal_bindings':len(records),'kernel_checked':False,'actual_source_semantics':False},indent=2)+'\n');print(len(records),'actual-domain bindings')
if __name__=='__main__':main()
