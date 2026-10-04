"""Mechanical full13x13 actual A0 capped Phi0 transport.

Each source leaf and every finite bound inequality is checked in Lean. Saved
bound tables are untrusted proposals. This uncompressed transport is a bridge
to subsequent checked small-residue balances, not a terminal Divs claim.
"""
import argparse
import hashlib
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]


def export(probe,prefix,manifest):
    if not 1 <= prefix <= 12:
        raise ValueError('actual A0 window has twelve steps')
    data=json.loads(probe.read_text())
    if data['format']!='actual-companion-minimal-valuation-coefficient/1' or data['bank']!='A':
        raise ValueError('actual A0 diagnostic required')
    orbit=data['orbits'][0]
    if orbit['power']!=6 or orbit['window']!=[-13,-2]:
        raise ValueError('wrong actual window')
    step=prefix-1
    vals=orbit['source_steps'][step]['valuations']
    bounds=orbit['stages'][step]['bounds']
    if len(vals)!=14 or len(bounds)!=13 or any(len(r)!=13 for r in bounds):
        raise ValueError('wrong dimensions')
    ns=f'JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix{prefix:02}'
    prev=f'JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix{step:02}'
    names={i:f'JonesRec.Ore.Check.K811.LeadingA0Source{step:02}Column{i:02}' for i in range(14)}
    imports=[prev,'JonesRec.Ore.Sys.IntegralSourceShift']
    imports += [names[i]+'.Actual' for i in range(14) if not(prefix==1 and i==0)]
    out=['import '+m for m in imports]+['set_option autoImplicit false','namespace '+ns,
        'open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv',
        'open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow']
    def residue(i):
        return 'Source.residue' if prefix==1 and i==0 else names[i]+'.Data.smallResidue'
    def chain(values,default):
        return '\n  '.join(f'if t = {i} then {values[i]} else' for i in range(14))+'\n  '+default
    out+=['def sourceOrder (t : ℕ) : ℕ :=\n  '+chain(vals,'0'),
        'noncomputable def sourceLead (t : ℕ) : ℚ[X] :=\n  '+chain([residue(i) for i in range(14)],f'(shiftPow (2 : ℚ) {step}) (Source.rb t)')]
    for i in range(14):
        out += [f'private theorem source{i} : Holds Source.pi {vals[i]}',
            f'    ((shiftPow (2 : ℚ) {step}) (Source.rb {i})) {residue(i)} := by']
        if prefix==1 and i==0:
            out += ['  change Holds Source.pi 1 ((Source.rb 0).comp (C (2 ^ 0 : ℚ) * X)) Source.residue', '  rw [pow_zero, C_1, one_mul, comp_X]', '  exact JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueBinding.actual_source_holds_small_residue']
        else:
            out += [f'  have h := {names[i]}.Actual.actual_source_holds',
                f'  have hp : {names[i]}.Data.divisor = Source.pi :=',
                '    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm',
                f'  change Holds _ {vals[i]}',
                f'    (((polyOfList (JonesRec.Ore.Check.K811.A2 {i})).comp (C (2 ^ {step} : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h',
                '  rw [mapped_integral_source_shift, hp] at h','  exact h']
    out += ['private theorem sources (t : ℕ) : Capped Source.pi 6 (sourceOrder t)',
        f'    ((shiftPow (2 : ℚ) {step}) (Source.rb t)) (sourceLead t) := by']
    for i in range(14):
        ind='  '+'  '*i
        out += [ind+f'by_cases h{i} : t = {i}',ind+'· subst t',
            ind+f'  have h := capped_of_holds source{i} (show {vals[i]} ≤ 6 by decide)',
            ind+'  simpa [sourceOrder, sourceLead] using h',ind+'·']
    ind='  '+'  '*14
    out += [ind+f'have h := capped_of_holds (LeadingResidue.exact Source.pi ((shiftPow (2 : ℚ) {step}) (Source.rb t)) 0) (show 0 ≤ 6 by decide)',
        ind+'simpa [sourceOrder, sourceLead, '+', '.join('h'+str(i) for i in range(14))+'] using h',
        'def sourceBound (t j : Fin 13) : ℕ :=',
        '  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceOrder 13 else 6) else sourceOrder t.val',
        'noncomputable def companionLead (t j : Fin 13) : ℚ[X] :=',
        '  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceLead 13 else 0) else -sourceLead t.val',
        'def bounds : List (List ℕ) := '+str(bounds),
        'def bound (i j : Fin 13) : ℕ := (bounds.getD i.val []).getD j.val 0',
        'noncomputable def leading (i j : Fin 13) : ℚ[X] :=',
        f'  ∑ t : Fin 13, if bound i j = {prev}.bound i t + sourceBound t j',
        f'    then {prev}.leading i t * companionLead t j else 0',
        'theorem actual_matrix (i j : Fin 13) :',
        f'    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) {prefix}) i j) (leading i j) := by',
        '  have hB (t : Fin 13) : Capped Source.pi 6 (sourceBound t j)',
        f'      (((C0poly Source.rb 13).map (shiftPow (2 : ℚ) {step})) t j) (companionLead t j) := by',
        f'    exact capped_shifted_companion_entry Source.pi 6 13 {step} Source.rb (2 : ℚ)',
        '      sourceOrder sourceLead (fun t _ => sources t) t j',
        f'  have hv : ∀ i t : Fin 13, {prev}.bound i t ≤ 6 := by decide +kernel',
        '  have hw : ∀ j t : Fin 13, sourceBound t j ≤ 6 := by decide +kernel',
        '  have hb : ∀ i j : Fin 13, bound i j ≤ 6 := by decide +kernel',
        f'  have hc : ∀ i j t : Fin 13, bound i j ≤ {prev}.bound i t + sourceBound t j := by decide +kernel',
        f'  exact capped_phi0_next_entry Source.pi Source.rb 13 (2 : ℚ) {step} 6',
        f'    {prev}.leading companionLead',
        f'    ({prev}.bound i) (fun t => sourceBound t j) i j (bound i j)',
        f'    ({prev}.actual_matrix i) hB (hv i) (hw j) (hb i j) (hc i j)',
        'end '+ns,'#print axioms '+ns+'.actual_matrix','']
    path=ROOT/'lean'/Path(*ns.split('.')).with_suffix('.lean')
    if path.exists() or manifest.exists():
        raise FileExistsError('preserve source/manifest')
    path.parent.mkdir(parents=True,exist_ok=True);path.write_text('\n'.join(out))
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1',kernel_checked=False,
        input_pins=[dict(path=str(probe.resolve()),sha256=sha(probe))],whole_divisibility=False,whole_minimality=False,
        modules=[dict(module=ns,path=str(path),source_sha256=sha(path),audited_theorems=[ns+'.actual_matrix'],semantic_division=False)]),indent=2)+'\n')
    return dict(prefix=prefix,entries=169,kernel_checked=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--probe',type=Path,required=True)
    p.add_argument('--prefix',type=int,required=True);p.add_argument('--manifest',type=Path,required=True)
    a=p.parse_args();print(json.dumps(export(a.probe,a.prefix,a.manifest)),flush=True)
