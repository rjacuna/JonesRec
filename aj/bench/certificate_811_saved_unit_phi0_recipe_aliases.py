"""Bind literal operands to the existing unit17/unit18/residue1 source recipes."""
import json,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def main():
    base=ROOT/'out/holonomic_source/parallel_811';rows=json.loads((base/'actual_saved_unit_phi0_binding_packet.json').read_text())['rows'];families=json.loads((base/'actual_integrated_third_core_eliminator_families.json').read_text())['rows'];records=[]
    output=base/'actual_saved_unit_phi0_recipe_alias_manifest.json'
    if output.exists():raise FileExistsError(output)
    for channel,part,recipe in [(0,'unit','ThirdSourceTensorUnit17Recipe811'),(1,'unit','ThirdSourceTensorUnit18Recipe811'),(1,'residue','ThirdSourceTensorResidue1Recipe811')]:
        family=next(f for f in families if f['family']==('missing_unit' if part=='unit' else 'residue') and f['channel']==channel)
        name=recipe.replace('ThirdSourceTensor','');ns='JonesRec.Holonomic.SavedUnitPhi0RecipeAliases811.'+name;imports={'JonesRec.Holonomic.'+recipe};body=[];count=0
        for r in rows:
            if r['channel']!=channel or not r[part]['numerator']:continue
            pairs=family[r['role']];pos=next(i for i,(index,_) in enumerate(pairs) if index==r['index']);assert pairs[pos][1]==r[part]
            active=[k for k in ['basis','unit','residue'] if r[k]['numerator']];literal=f'JonesRec.Holonomic.SavedUnitPhi0All811.C{channel}{r["role"].title()}{r["index"]:02d}'
            if len(active)==1:term=literal+'.component v N Z'
            else:
                literal+='.Actual';side='left' if active[0]==part else 'right';term=f'{literal}.{side}Num v N Z / {literal}.{side}Den v N Z'
            imports.add(literal)
            thm=f'{r["role"]}{r["index"]:02d}_binding';body += [f'theorem {thm} (v N Z : K) :',f'    {term} = JonesRec.Holonomic.{recipe}.{r["role"]}Weights v N Z {pos} := by rfl',f'#print axioms {thm}'];count+=1
        p=ROOT/'lean'/Path(*ns.split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True)
        if p.exists():raise FileExistsError(p)
        p.write_text('\n'.join(['import '+i for i in sorted(imports)]+[f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000','set_option maxHeartbeats 3000000']+body+['end',f'end {ns}'])+'\n')
        records.append({'module':ns,'source':str(p.relative_to(ROOT)),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'alias_count':count})
    output.write_text(json.dumps({'modules':records,'kernel_checked':False,'alias_count':sum(r['alias_count'] for r in records)},indent=2)+'\n');print(records)
if __name__=='__main__':main()
