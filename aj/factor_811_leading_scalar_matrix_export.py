"""Full-matrix linear-orbit scalar compression, with bounded balance leaves.

Every unsaturated coordinate gets an exact checked scalar balance. Actual
source identities remain explicit in Data; external values are proposals.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]


def qliteral(value):
    v=Fraction(value)
    return f'({v.numerator} : ℚ) / {v.denominator}'


def export(probe,prefix,manifest,rows,data_receipt=None):
    if not 2 <= prefix <= 12 or manifest.exists():
        raise ValueError('new actual scalar stage2 through12 required')
    d=json.loads(probe.read_text());o=d['orbits'][0];step=prefix-1
    if d['bank']!='A' or o['power']!=6 or o['window']!=[-13,-2]:
        raise ValueError('actual A0 window required')
    vals=o['source_steps'][step]['valuations'];stage=o['stages'][step]
    if any(len(z)>1 for row in stage['leading'] for z in row):
        raise ValueError('constant-residue backend cannot process a quadratic orbit')
    prev='JonesRec.Ore.Check.K811.LeadingA0Rows.Matrix01Scalar' if prefix==2 else f'JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage{prefix-1:02}.Actual'
    ns=f'JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage{prefix:02}';modules=[]
    src={i:f'JonesRec.Ore.Check.K811.LeadingA0Source{step:02}Column{i:02}' for i in range(14)}
    alias={i:f'JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step{step:02}Column{i:02}' for i in range(14)}
    def save(label,imports,body,audits):
        mod=ns+'.'+label;p=ROOT/'lean'/Path(*mod.split('.')).with_suffix('.lean')
        if p.exists() and not(label=='Data' and data_receipt is not None):raise FileExistsError('preserve source')
        p.parent.mkdir(parents=True,exist_ok=True)
        lines=['import '+m for m in imports]+['set_option autoImplicit false','namespace '+mod,
            'open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv',
            'open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow']+body+['end '+mod]+['#print axioms '+mod+'.'+t for t in audits]+['']
        text='\n'.join(lines)
        if p.exists() and label=='Data' and data_receipt is not None:
            receipt=json.loads(data_receipt.read_text())
            olean=ROOT/'lean/.lake/build/lib/lean'/Path(*mod.split('.')).with_suffix('.olean')
            if p.read_text()!=text or receipt.get('format')!='actual-two-step-binding/1' or receipt.get('kernel_checked') is not True or receipt.get('module')!=mod or receipt.get('source_sha256')!=hashlib.sha256(p.read_bytes()).hexdigest() or receipt.get('olean_sha256')!=hashlib.sha256(olean.read_bytes()).hexdigest():
                raise ValueError('stale or mismatched checked Data dependency')
            return
        p.write_text(text);modules.append(dict(module=mod,path=str(p),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),audited_theorems=[mod+'.'+t for t in audits],semantic_division=False))
    values='['+', '.join('['+', '.join(qliteral(z[0] if z else '0') for z in row)+']' for row in stage['leading'])+']'
    body=['def sourceOrders : List ℕ := '+str(vals),'def sourceOrder (t : ℕ) : ℕ := sourceOrders.getD t 0',
        'def sourceValues : List ℚ := ['+', '.join(alias[i]+'.value' for i in range(14))+']',
        'def sourceValue (t : ℕ) : ℚ := sourceValues.getD t 0']
    for i in range(14):
        body += [f'private theorem source{i} : Holds Source.pi {vals[i]}',
            f'    ((shiftPow (2 : ℚ) {step}) (Source.rb {i})) (C {alias[i]}.value) := by',
            f'  have h := {src[i]}.Actual.actual_source_holds',
            f'  have hp : {src[i]}.Data.divisor = Source.pi :=',
            '    JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding.actual_point_binding.symm',
            f'  change Holds _ {vals[i]}',
            f'    (((polyOfList (JonesRec.Ore.Check.K811.A2 {i})).comp (C (2 ^ {step} : ℤ) * X)).map (Int.castRingHom ℚ)) _ at h',
            f'  rw [mapped_integral_source_shift, hp, {alias[i]}.actual_residue] at h','  exact h']
    body += ['private theorem sourcesFin (t : Fin 14) : Capped Source.pi 6 (sourceOrder t.val)',
        f'    ((shiftPow (2 : ℚ) {step}) (Source.rb t.val)) (C (sourceValue t.val)) := by','  fin_cases t']
    for i in range(14):
        body += [f'  · have h := capped_of_holds source{i} (show {vals[i]} ≤ 6 by decide)',
            '    simpa [sourceOrder, sourceOrders, sourceValue, sourceValues] using h']
    body += ['def sourceBound (t j : Fin 13) : ℕ :=',
        '  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceOrder 13 else 6) else sourceOrder t.val',
        'def companionScalar (t j : Fin 13) : ℚ :=',
        '  if j.val + 1 < 13 then (if t.val = j.val + 1 then sourceValue 13 else 0) else -sourceValue t.val',
        'theorem companion (t j : Fin 13) : Capped Source.pi 6 (sourceBound t j)',
        f'    (((C0poly Source.rb 13).map (shiftPow (2 : ℚ) {step})) t j) (C (companionScalar t j)) := by',
        f'  have h := capped_shifted_companion_entry Source.pi 6 13 {step} Source.rb (2 : ℚ)',
        '    sourceOrder (fun t => C (sourceValue t))',
        '    (fun t ht => sourcesFin ⟨t, by omega⟩) t j',
        '  unfold sourceBound companionScalar','  split_ifs at h ⊢ <;> simpa only [C_0, C_neg] using h',
        'def bounds : List (List ℕ) := '+str(stage['bounds']),
        'def bound (i j : Fin 13) : ℕ := (bounds.getD i.val []).getD j.val 0',
        'def values : List (List ℚ) := '+values,
        'def scalar (i j : Fin 13) : ℚ := (values.getD i.val []).getD j.val 0',
        'def rawScalar (i j : Fin 13) : ℚ :=',
        f'  ∑ t : Fin 13, if bound i j = {prev}.bound i t + sourceBound t j',
        f'    then {prev}.scalar i t * companionScalar t j else 0',
        f'theorem previous_bounds : ∀ i t : Fin 13, {prev}.bound i t ≤ 6 := by decide +kernel',
        'theorem source_bounds : ∀ j t : Fin 13, sourceBound t j ≤ 6 := by decide +kernel',
        'theorem bounds_checked : ∀ i j : Fin 13, bound i j ≤ 6 := by decide +kernel',
        f'theorem costs_checked : ∀ i j t : Fin 13, bound i j ≤ {prev}.bound i t + sourceBound t j := by decide +kernel',
        'theorem actual_entry (i j : Fin 13)',
        '    (hbalance : bound i j < 6 → rawScalar i j = scalar i j) :',
        f'    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) {prefix}) i j) (C (scalar i j)) := by',
        f'  exact capped_phi0_next_constant_entry Source.pi Source.rb 13 (2 : ℚ) {step} 6',
        f'    {prev}.scalar companionScalar ({prev}.bound i) (fun t => sourceBound t j)',
        f'    i j (bound i j) (scalar i j) ({prev}.actual_matrix i) (fun t => companion t j)',
        '    (previous_bounds i) (source_bounds j) (bounds_checked i j) (costs_checked i j) hbalance']
    save('Data',[prev,'JonesRec.Ore.Sys.LeadingResidueConstantMatrix','JonesRec.Ore.Sys.LeadingResidueCompanion','JonesRec.Ore.Sys.IntegralSourceShift','Mathlib.Tactic.FinCases']+[src[i]+'.Actual' for i in range(14)]+[alias[i] for i in range(14)],body,['companion','costs_checked','actual_entry'])
    for row in rows:
        if not 0 <= row <13:raise ValueError('invalid row')
        balances=[]
        for col,b in enumerate(stage['bounds'][row]):
            if b==6:continue
            label=f'Balance{row:02}Column{col:02}';balances.append(label)
            save(label,[ns+'.Data'],[f'theorem balance : Data.rawScalar {row} {col} = Data.scalar {row} {col} := by decide +kernel'],['balance'])
        body=[f'theorem actual_row (j : Fin 13) :',f'    Capped Source.pi 6 (Data.bound {row} j) ((Phi0 Source.rb 13 (2 : ℚ) {prefix}) {row} j) (C (Data.scalar {row} j)) := by',f'  apply Data.actual_entry {row} j','  intro hb','  fin_cases j']
        for col,b in enumerate(stage['bounds'][row]):
            if b==6:body += ['  · norm_num [Data.bound, Data.bounds] at hb']
            else:body += [f'  · exact Balance{row:02}Column{col:02}.balance']
        save(f'Row{row:02}',[ns+'.Data']+[ns+'.'+x for x in balances],body,['actual_row'])
    manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1',kernel_checked=False,input_pins=[dict(path=str(probe.resolve()),sha256=hashlib.sha256(probe.read_bytes()).hexdigest())],whole_divisibility=False,whole_minimality=False,checked_data_dependency=None if data_receipt is None else dict(path=str(data_receipt.resolve()),sha256=hashlib.sha256(data_receipt.read_bytes()).hexdigest()),selected_rows=rows,modules=modules),indent=2)+'\n')
    return dict(prefix=prefix,modules=len(modules),rows=rows,kernel_checked=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--probe',type=Path,required=True)
    p.add_argument('--prefix',type=int,required=True);p.add_argument('--manifest',type=Path,required=True)
    p.add_argument('--row',type=int,action='append',required=True);p.add_argument('--data-receipt',type=Path);a=p.parse_args()
    print(json.dumps(export(a.probe,a.prefix,a.manifest,a.row,a.data_receipt)),flush=True)
