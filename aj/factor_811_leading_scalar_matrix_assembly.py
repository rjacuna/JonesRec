"""Assemble all13 checked canonical rows into an actual169-entry Phi0 stage.

At the final A0 window, explicit zero leading scalars and checked bounds yield
full divisibility by the sixth power. No sequence/Ann premise is introduced.
"""
import argparse
import hashlib
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]


def export(prefix,manifest):
    if not 2<=prefix<=12 or manifest.exists():raise ValueError('new actual stage2..12 manifest required')
    base=f'JonesRec.Ore.Check.K811.LeadingA0ScalarMatrices.Stage{prefix:02}';ns=base+'.Actual'
    rows=[base+f'.Row{i:02}' for i in range(13)]
    out=['import '+m for m in rows]+['set_option autoImplicit false','namespace '+ns,
        'open Polynomial JonesRec.Ore.DCurv','open JonesRec.Ore.DCurv.LeadingResidue JonesRec.Ore.Check.K811.LeadingA0InitialRow',
        'abbrev bound := Data.bound','abbrev scalar := Data.scalar',
        'theorem actual_matrix (i j : Fin 13) :',
        f'    Capped Source.pi 6 (bound i j) ((Phi0 Source.rb 13 (2 : ℚ) {prefix}) i j) (C (scalar i j)) := by','  fin_cases i']
    out += [f'  · exact Row{i:02}.actual_row j' for i in range(13)]
    audits=['actual_matrix']
    if prefix==12:
        out += ['theorem final_division (i j : Fin 13) : Source.pi ^ 6 ∣',
            '    (Phi0 Source.rb 13 (2 : ℚ) 12) i j := by',
            '  have hb : ∀ i j : Fin 13, 6 ≤ bound i j + 1 := by decide +kernel',
            '  have hz : ∀ i j : Fin 13, scalar i j = 0 := by decide +kernel',
            '  exact capped_final (actual_matrix i j) (hb i j) (by rw [hz i j, C_0]; simp)']
        audits.append('final_division')
        orbit = 'JonesRec.Ore.Check.K811.IntegralA0.OrbitBinding'
        point = 'JonesRec.Ore.Check.K811.LeadingA0Source00Column00.OrbitBinding'
        out += ['open JonesRec.Ore.Sys',
            'theorem actual_orbit_window_division (i j : Fin 13) :',
            f'    ptPoly (2 : ℚ) (canOf K811N.orbsA {orbit}.orbitIndex)',
            f'      (aOf K811N.orbsA {orbit}.orbitIndex) ^',
            f'      (∑ t ∈ Finset.range (wOf K811N.orbsA {orbit}.orbitIndex),',
            f'        onOf K811N.orbsA {orbit}.orbitIndex t) ∣',
            f'    Phi0 Source.rb 13 (2 : ℚ) (wOf K811N.orbsA {orbit}.orbitIndex) i j := by',
            f'  rw [{orbit}.orbit_power, {orbit}.orbit_w, ← {point}.actual_point_binding]',
            '  exact final_division i j']
        audits.append('actual_orbit_window_division')
    out += ['end '+ns]+['#print axioms '+ns+'.'+x for x in audits]+['']
    p=ROOT/'lean'/Path(*ns.split('.')).with_suffix('.lean')
    if p.exists():raise FileExistsError('preserve actual stage source')
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text('\n'.join(out))
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1',kernel_checked=False,
        input_pins=[dict(path=str(ROOT/'lean'/Path(*m.split('.')).with_suffix('.lean')),sha256=sha(ROOT/'lean'/Path(*m.split('.')).with_suffix('.lean'))) for m in rows],
        whole_divisibility=False,whole_minimality=False,source_bank='actual A0/q2, cap6',
        modules=[dict(module=ns,path=str(p),source_sha256=sha(p),audited_theorems=[ns+'.'+x for x in audits],semantic_division=prefix==12)]),indent=2)+'\n')
    return dict(prefix=prefix,entries=169,terminal_division_proposed=prefix==12,kernel_checked=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--prefix',type=int,required=True)
    p.add_argument('--manifest',type=Path,required=True);a=p.parse_args();print(json.dumps(export(a.prefix,a.manifest)),flush=True)
