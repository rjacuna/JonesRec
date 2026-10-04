"""Export all original phi0 coefficient bindings using shared-denominator leaves.

Literal arithmetic only: actual recipe aliases and domain guards are separate.
Every output is immutable; no module or manifest is overwritten.
"""
import json,hashlib
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly,degrees
from certificate_811_target_born_dense_lean import emit,mass,M,A,sub
ROOT=Path(__file__).resolve().parents[2]
def main():
    source=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_binding_packet.json';rows=json.loads(source.read_text())['rows'];records=[]
    dest=ROOT/'lean/JonesRec/Holonomic/SavedUnitPhi0All811';manifest=source.parent/'actual_saved_unit_phi0_all_lean_manifest.json'
    if manifest.exists() or dest.exists():raise FileExistsError('preserve existing full binding export')
    def p(t):return poly([[e+[0],c] for e,c in t])
    def save(ns,body,imports):
        f=ROOT/'lean'/Path(*ns.split('.')).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True)
        if f.exists():raise FileExistsError(f)
        text='\n'.join(['import '+i for i in imports]+[f'namespace {ns}','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000','set_option maxHeartbeats 3000000','set_option exponentiation.threshold 100000000']+body+['end',f'end {ns}'])+'\n';f.write_text(text)
        records.append({'module':ns,'source':str(f.relative_to(ROOT)),'source_sha256':hashlib.sha256(f.read_bytes()).hexdigest()})
    def leaf(ns,e):
        ds=degrees(e);L=max(ds)+1;bits=max(1,mass(e).bit_length());base=1<<bits;bound=bits*(1+sum(ds[i]*(L+1)**i for i in range(4)))
        if bound>50000000:raise ValueError(('oversized packed leaf',ns,bound))
        save(ns,[f'def circuit : Recon.PolynomialCircuit.Expr 4 := {emit(e)}','theorem checked (v N Z Y : K) : Recon.PolynomialCircuit.eval ![v,N,Z,Y] circuit = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound circuit {L} {base} [{base}] 0 (by decide) ![v,N,Z,Y]','#print axioms checked'],['JonesRec.Recon.PackedModularCircuit'])
    for r in rows:
        ns=f'JonesRec.Holonomic.SavedUnitPhi0All811.C{r["channel"]}{r["role"].title()}{r["index"]:02d}'
        active=[k for k in ['basis','unit','residue'] if r[k]['numerator']]
        if len(active)==1:
            assert r['original']==r[active[0]]
            fraction=lambda x:'('+emit(p(x['numerator']))+'), ('+emit(p(x['denominator']))+')'
            body=[]
            for name,x in [('original',r['original']),('component',r[active[0]])]:
                body += [f'def {name} (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] {emit(p(x["numerator"]))} / Recon.PolynomialCircuit.eval ![v,N,Z,1] {emit(p(x["denominator"]))}']
            body+=['theorem coefficient_binding (v N Z : K) : original v N Z = component v N Z := by rfl','#print axioms coefficient_binding']
            save(ns,body,['JonesRec.Recon.PolynomialCircuit']);records[-1]['coordinate']=[r['channel'],r['role'],r['index']];records[-1]['active_components']=active
            continue
        assert len(active)==2
        clear=source.parent/f'actual_saved_unit_phi0_clear_{r["channel"]}_{r["role"]}_{r["index"]}.json';d=json.loads(clear.read_text());assert d['binding']==r and d['common_denominator']==r['original']['denominator']
        a,b=active;expr={'originalNum':p(r['original']['numerator']),'originalDen':p(r['original']['denominator'])}
        for label,k in [('left',a),('right',b)]:
            expr[label+'Num']=p(r[k]['numerator']);expr[label+'Den']=p(r[k]['denominator']);expr[label+'Multiplier']=p(d['multipliers'][k])
            leaf(ns+'.'+label.title()+'Denominator',sub(M(expr[label+'Den'],expr[label+'Multiplier']),expr['originalDen']))
        leaf(ns+'.Numerator',sub(A(M(expr['leftNum'],expr['leftMultiplier']),M(expr['rightNum'],expr['rightMultiplier'])),expr['originalNum']))
        body=[f'def {k} (v N Z : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,1] {emit(e)}' for k,e in expr.items()]
        for label in ['left','right']:
            body += [f'theorem {label}_denominator (v N Z : K) : {label}Den v N Z * {label}Multiplier v N Z = originalDen v N Z := by',f'  have h := {label.title()}Denominator.checked v N Z (1:K)',f'  change {label}Den v N Z * {label}Multiplier v N Z + (((-1 : ℤ) : K))*originalDen v N Z = 0 at h','  linear_combination h']
        body += ['theorem numerator (v N Z : K) : leftNum v N Z * leftMultiplier v N Z + rightNum v N Z * rightMultiplier v N Z = originalNum v N Z := by','  have h := Numerator.checked v N Z (1:K)','  change leftNum v N Z * leftMultiplier v N Z + rightNum v N Z * rightMultiplier v N Z + (((-1 : ℤ) : K))*originalNum v N Z = 0 at h','  linear_combination h','theorem coefficient_binding (v N Z : K) (ho : originalDen v N Z ≠ 0)','    (hl : leftDen v N Z ≠ 0) (hr : rightDen v N Z ≠ 0) :','    originalNum v N Z / originalDen v N Z =','      leftNum v N Z / leftDen v N Z + rightNum v N Z / rightDen v N Z := by']
        for label,hyp in [('left','hl'),('right','hr')]:
            body += [f'  have h{label} : {label}Num v N Z / {label}Den v N Z =',f'      ({label}Num v N Z * {label}Multiplier v N Z) / originalDen v N Z := by',f'    apply (div_eq_div_iff {hyp} ho).2',f'    rw [← {label}_denominator v N Z]','    ring']
        body += ['  rw [← numerator v N Z, add_div, ← hleft, ← hright]','#print axioms coefficient_binding']
        save(ns+'.Actual',body,[ns+'.LeftDenominator',ns+'.RightDenominator',ns+'.Numerator','Mathlib.Tactic']);records[-1]['coordinate']=[r['channel'],r['role'],r['index']];records[-1]['active_components']=active
    manifest.write_text(json.dumps({'input':{'path':str(source.relative_to(ROOT)),'sha256':hashlib.sha256(source.read_bytes()).hexdigest()},'modules':records,'literal_bindings':len(rows),'kernel_checked':False,'actual_source_semantics':False},indent=2)+'\n');print(len(records),'modules for',len(rows),'bindings')
if __name__=='__main__':main()
