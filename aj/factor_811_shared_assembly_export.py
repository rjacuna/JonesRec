"""Reproduce the actual class0 shared-frame assembly proposals.

This fixed pilot produces proof sources; it does not check them or infer
minimality. Kernel receipts are produced separately. Refuse to replace any
source or manifest, including previously failed attempts.
"""
import argparse
from pathlib import Path
import json, hashlib

def export_loop(root, manifest):
    if manifest.exists():
        raise FileExistsError('preserve manifest ' + str(manifest))
    r = root
    prefix = 'JonesRec.Ore.Check.K811.SharedWeightedClass0'
    ns = 'JonesRec.Ore.Sys.K811Q2Order3Class0'
    p = r / 'lean' / Path(*prefix.split('.')) / 'ActualLoop.lean'
    assert not p.exists()
    s = f'import {prefix}.Weights.Weight45\nimport JonesRec.Ore.Sys.WitnessWeightedFinite\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace {ns}\nopen JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv\n'
    for name, kind, vals, default in [('xs', 'ZMod ww.p', [f'xx{j}' for j in range(47)], '0'), ('ss', 'ZMod ww.p', [f'ss{j}' for j in range(47)], '0'), ('frames', 'List (List (ZMod ww.p))', [f'VV{j}' for j in range(47)], '[]'), ('weights', 'ZMod ww.p', [f'(weightNat{j} : ZMod ww.p)' for j in range(46)], '0')]:
        s += f"noncomputable def {name} (j : ℕ) : {kind} := [{', '.join(vals)}].getD j {default}\n"
    proofs = [('all_x', 'xs j * gg = xs (j+1)', 46, 'j < 46', 'xpos', lambda j: f'xx{j} * gg = xx{j + 1}'), ('all_s', 'ss j * (denv (xs j) * iv (numv (xs j))) = ss (j+1)', 46, 'j < 46', 'spos', lambda j: f'ss{j} * (denv xx{j} * iv (numv xx{j})) = ss{j + 1}'), ('all_frames', 'mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv (xs j)).getD l 0) (frames j) = frames (j+1)', 46, 'j < 46', 'vpos', lambda j: f'mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx{j}).getD l 0) VV{j} = VV{j + 1}'), ('all_weights', 'ee.getD j 0 * ss j * (DD (xs j) * Di) = weights j', 46, 'j < 46', 'coefficient', lambda j: f'ee.getD {j} 0 * ss{j} * (DD xx{j} * Di) = (weightNat{j} : ZMod ww.p)'), ('all_shapes', 'Shape LL.length (frames j)', 47, 'j ≤ 46', 'shape', lambda j: f'Shape LL.length VV{j}')]
    for name, goal, count, bound, stem, change in proofs:
        s += f'theorem {name} : ∀ j, {bound} → {goal} := by\n  have hf : ∀ j : Fin {count}, {goal} := by\n    intro j\n    fin_cases j\n'
        for j in range(count):
            s += f'    · change {change(j)}\n      exact {stem}{j}\n'
        s += '  intro j hj\n  exact hf ⟨j, by omega⟩\n'
    s += 'theorem actual_matrix_sum : ww.actualMatrix c sourceRows =\n    ∑ j : Fin 46, weights j.val • toMat LL.length (frames j.val) := by\n  rw [← weightedMatrixSum_eq_fin]\n  have ht := witLoop_matrix_of_checked_frames kk nn LL rv numv denv DD iv gg Di ee\n    46 xs ss frames weights all_x all_s all_frames all_weights all_shapes\n    46 0 (zeroL LL.length) (by omega) (shape_zeroL LL.length)\n  change toMat LL.length (witLoop kk nn LL rv numv denv DD iv gg Di ee\n    46 0 (xs 0) (ss 0) (frames 0) (zeroL LL.length)) = _\n  simpa only [toMat_zeroL, zero_add] using ht\n'
    s += f'end {ns}\n#print axioms {ns}.actual_matrix_sum\n'
    p.write_text(s)
    m = dict(format='actual-two-step-binding-pilot/1', kernel_checked=False, modules=[dict(module=prefix + '.ActualLoop', path=str(p), source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(), audited_theorems=[ns + '.actual_matrix_sum'], semantic_division=False)])
    manifest.write_text(json.dumps(m, indent=2) + '\n')

def export_bank(root, manifest):
    if manifest.exists():
        raise FileExistsError('preserve manifest ' + str(manifest))
    r = root
    prefix = 'JonesRec.Ore.Check.K811.SharedWeightedClass0'
    ns = 'JonesRec.Ore.Sys.K811Q2Order3Class0'
    p = r / 'lean' / Path(*prefix.split('.')) / 'PackBank.lean'
    assert not p.exists()
    s = f'import {prefix}.ActualLoop\n' + ''.join((f'import {prefix}.Packs.Pack{j:02d}\n' for j in range(46))) + 'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace ' + ns + '\nopen JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv\n'
    for name, ty, vals, default in [('natFrameRow', 'List ℕ', [f'frameNatRow{j}' for j in range(46)], 'fun _ => []'), ('packFrameRow', 'ℕ', [f'framePackedRow{j}' for j in range(46)], 'fun _ => 0'), ('sumFrameRow', 'ℕ', [f'frameRowSum{j}' for j in range(46)], 'fun _ => 0')]:
        s += f"noncomputable def {name} (j : Fin 46) (i : Fin 66) : {ty} := ([{', '.join(vals)}].getD j.val ({default})) i\n"
    s += 'def natWeights (j : Fin 46) : ℕ := [' + ', '.join((f'weightNat{j}' for j in range(46))) + '].getD j.val 0\n'
    for name, goal, stem, change in [('all_frame_casts', '(natFrameRow j i).map (Nat.cast : ℕ → ZMod ww.p) = (frames j.val).getD i.val []', 'frame_cast', lambda j: f'(frameNatRow{j} i).map (Nat.cast : ℕ → ZMod ww.p) = VV{j}.getD i.val []'), ('all_frame_packs', 'Nat.ofDigits packBase (natFrameRow j i) = packFrameRow j i', 'frame_pack', lambda j: f'Nat.ofDigits packBase (frameNatRow{j} i) = framePackedRow{j} i'), ('all_frame_sums', '(natFrameRow j i).sum = sumFrameRow j i', 'frame_sum', lambda j: f'(frameNatRow{j} i).sum = frameRowSum{j} i')]:
        s += f'theorem {name} (j : Fin 46) (i : Fin 66) : {goal} := by\n  fin_cases j\n'
        for j in range(46):
            s += f'  · change {change(j)}\n    exact {stem}{j} i\n'
    s += 'theorem actual_weight_casts (j : Fin 46) : (natWeights j : ZMod ww.p) = weights j.val := by\n  fin_cases j <;> rfl\nend ' + ns + '\n'
    audits = [ns + '.' + x for x in ['all_frame_casts', 'all_frame_packs', 'all_frame_sums', 'actual_weight_casts']]
    s += ''.join(('#print axioms ' + a + '\n' for a in audits))
    p.write_text(s)
    m = dict(format='actual-two-step-binding-pilot/1', kernel_checked=False, modules=[dict(module=prefix + '.PackBank', path=str(p), source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(), audited_theorems=audits, semantic_division=False)])
    manifest.write_text(json.dumps(m, indent=2) + '\n')

def export_actual(root, manifest):
    if manifest.exists():
        raise FileExistsError('preserve manifest ' + str(manifest))
    r = root
    prefix = 'JonesRec.Ore.Check.K811.SharedWeightedClass0'
    ns = 'JonesRec.Ore.Sys.K811Q2Order3Class0'
    p = r / 'lean' / Path(*prefix.split('.')) / 'Actual.lean'
    assert not p.exists()
    s = ''.join((f'import {prefix}.Balances.Row{i:02d}\n' for i in range(66))) + f'import {prefix}.Inverse\nimport JonesRec.Ore.Sys.WitnessWeightedRows\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace {ns}\nopen JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv Polynomial Matrix\n'
    s += 'def outputRows : List (List ℕ) := [' + ', '.join((f'outputRow{i}' for i in range(66))) + ']\n'
    s += 'theorem all_row_polynomials (i : Fin 66) :\n    (∑ j : Fin 46, C (weights j.val) * polyL ((frames j.val).getD i.val [])) =\n      polyL ((outputRows.map (List.map (Nat.cast : ℕ → ZMod ww.p))).getD i.val []) := by\n  fin_cases i\n'
    for i in range(66):
        s += f'  · change (∑ j : Fin 46, C (weights j.val) * polyL ((frames j.val).getD {i} [])) = polyL (outputRow{i}.map (Nat.cast : ℕ → ZMod ww.p))\n    exact row_polynomial{i}\n'
    s += 'theorem actual_matrix_0 : ww.actualMatrix c sourceRows =\n    Packed811Order3Class0.A.map (Nat.cast : ℕ → ZMod ww.p) := by\n  rw [actual_matrix_sum]\n  have hm := weighted_matrix_eq_of_row_polynomials 66 46\n    (fun j => weights j.val) (fun j => frames j.val)\n    (outputRows.map (List.map (Nat.cast : ℕ → ZMod ww.p))) all_row_polynomials\n  calc\n    _ = toMat 66 (outputRows.map (List.map (Nat.cast : ℕ → ZMod ww.p))) := hm\n    _ = Packed811Order3Class0.A.map (Nat.cast : ℕ → ZMod ww.p) := by decide +kernel\n\ntheorem actual_nonsingular_0 : (ww.actualMatrix c sourceRows).det ≠ 0 := by\n  rw [actual_matrix_0]\n  exact Packed811Order3Class0.nonsingular\n\ntheorem class_excluded_0 :\n    ¬ HasPolySol JonesRec.Ore.Check.K811.Rop c.n c.k\n      (c.ratio (List.replicate c.orbits.length 0) ww.t0)\n      (DOf c.g c.orbits (List.replicate c.orbits.length 0))\n      (c.dcl (List.replicate c.orbits.length 0) ww.t0) := by\n  refine not_hasPolySol_of_witSideCheck c (by norm_num [c]) (by decide +kernel)\n    JonesRec.Ore.Check.K811.Rop sourceRows ?_ ?_ ww ?_ side_check_0 actual_nonsingular_0\n  · intro i _\n    exact JonesRec.Ore.Check.K811.coeff_Rop i\n  · exact JonesRec.Ore.Check.K811.Rop_exactOrd.2\n  · exact (inferInstance : Fact Packed811Order3Class0.p.Prime).out\nend JonesRec.Ore.Sys.K811Q2Order3Class0\n#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.actual_matrix_0\n#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.actual_nonsingular_0\n#print axioms JonesRec.Ore.Sys.K811Q2Order3Class0.class_excluded_0\n'
    p.write_text(s)
    audits = [ns + '.actual_matrix_0', ns + '.actual_nonsingular_0', ns + '.class_excluded_0']
    m = dict(format='actual-two-step-binding-pilot/1', kernel_checked=False, scope='actual class exclusion; not full minimality', modules=[dict(module=prefix + '.Actual', path=str(p), source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(), audited_theorems=audits, semantic_division=False)])
    manifest.write_text(json.dumps(m, indent=2) + '\n')
if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage', choices=['loop', 'bank', 'actual'], required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    args = parser.parse_args()
    globals()['export_' + args.stage](Path(__file__).resolve().parents[1], args.manifest)
