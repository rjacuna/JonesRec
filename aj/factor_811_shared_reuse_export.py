"""Reuse the checked class0 frame/pack bank for a fresh small raw3 class.

Source equality, field, exterior order and initial point are checked by Lean
types. Class-specific scalar transitions, packed row bounds, output matrix and
inverse remain fresh obligations. This exporter never certifies an exclusion.
"""
import argparse
import hashlib
import json
import re
import tempfile
from pathlib import Path
from factor_811_weighted_rows_export import export as rows_export

ROOT = Path(__file__).resolve().parents[1]
PREFIX0 = 'JonesRec.Ore.Check.K811.SharedWeightedClass0'
NS0 = 'JonesRec.Ore.Sys.K811Q2Order3Class0'
OPTIONS = 'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\n'


def export(leaf, certificate, ci, root, manifest):
    if ci not in [1, 2, 3, 4]:
        raise ValueError('bounded reuse pilot supports raw3 classes1–4')
    cert = json.loads(certificate.read_text())
    count = cert['count']
    if not 1 <= count <= 46 or cert['dimension'] != 66:
        raise ValueError('frame cache has46 steps in dimension66')
    bank = json.loads((ROOT/'out/mincert/8_11_R66_class0_shared_weighted_row_sum_probe/shared_frame_row_packs.json').read_text())
    if cert['prime'] != bank['prime'] or cert['base'] != bank['base']:
        raise ValueError('explicit shared field and packing base must match')
    text = leaf.read_text()
    scalar = {int(j): int(v) for j, v in re.findall(r'^def ss(\d+) :[^\n]+ := (\d+)$', text, re.M)}
    weights = {int(j): int(v) for j, v in re.findall(r'^theorem coefficient(\d+) :[^\n]+ = \((\d+) : ZMod ww.p\)', text, re.M)}
    if set(weights) != set(range(count)) or set(scalar) != set(range(count+1)):
        raise ValueError('incomplete scalar proposal')
    if cert['weights'] != [weights[j] for j in range(count)]:
        raise ValueError('row certificate weights differ from source proposal')
    prefix = PREFIX0.replace('Class0', f'Class{ci}')
    ns = NS0.replace('Class0', f'Class{ci}')
    directory = root/'lean'/Path(*prefix.split('.'))
    if directory.exists() or manifest.exists():
        raise FileExistsError('preserve existing source/manifest')
    directory.mkdir(parents=True)
    modules = []

    def write(name, source, audits):
        path = directory/Path(*name.split('.')).with_suffix('.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        source = re.sub(r'^\s*#print axioms [^\n]*\n', '', source, flags=re.M)
        source += ''.join('#print axioms '+a+'\n' for a in audits)
        path.write_text(source)
        modules.append(dict(module=prefix+'.'+name, path=str(path.resolve()),
            source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
            audited_theorems=audits, semantic_division=False))

    def rename(source):
        return source.replace(PREFIX0, prefix).replace(NS0, ns).replace('Packed811Order3Class0', f'Packed811Order3Class{ci}')

    header = text.split(f'namespace Packed811Order3Class{ci}', 1)[0]
    header = re.sub(r'^#print axioms .*\n', '', header, flags=re.M)
    write('System', header, [ns+f'.side_check_{ci}'])
    prelude = (f'import {prefix}.System\nimport {PREFIX0}.PackBank\n'+OPTIONS+
        f'namespace {ns}\nopen JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv\n'
        f'abbrev ww := w{ci}\nabbrev kk := c.k-1\nabbrev nn := c.n\nabbrev LL := subsL (kk+1) nn\n'
        'noncomputable abbrev rv : ℕ → ZMod ww.p → ZMod ww.p := fun l y => hornerZ (sourceRows l) y\n'
        'abbrev gg : ZMod ww.p := (c.g : ℤ)\nabbrev numv := ww.numv\nabbrev denv := ww.denv\n'
        'abbrev DD := DvOf ww.p c.g c.orbits (List.replicate c.orbits.length 0)\n'
        'abbrev iv := invZ ww.p\nabbrev Di := iv (DD (ww.x0 : ZMod ww.p))\nabbrev ee := orbEL gg ww.d\n'
        f'abbrev packBase := {NS0}.packBase\n')
    prelude = prelude.replace(OPTIONS, OPTIONS+'set_option autoImplicit false\n')
    for j in range(count+1):
        prelude += f'abbrev xx{j} : ZMod ww.p := {NS0}.xx{j}\nabbrev VV{j} : List (List (ZMod ww.p)) := {NS0}.VV{j}\n'
    for j in range(count+1):
        prelude += f'theorem shape{j} : Shape LL.length VV{j} := by exact {NS0}.shape{j}\n'
        if j == count:
            continue
        prelude += (f'theorem xpos{j} : xx{j} * gg = xx{j+1} := by exact {NS0}.xpos{j}\n'
            f'theorem vpos{j} : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx{j}).getD l 0) VV{j} = VV{j+1} := by exact {NS0}.vpos{j}\n'
            f'noncomputable abbrev frameNatRow{j} := {NS0}.frameNatRow{j}\n'
            f'abbrev framePackedRow{j} := {NS0}.framePackedRow{j}\n'
            f'abbrev frameRowSum{j} := {NS0}.frameRowSum{j}\n'
            f'theorem frame_cast{j} (i : Fin 66) : (frameNatRow{j} i).map (Nat.cast : ℕ → ZMod ww.p) = VV{j}.getD i.val [] := by exact {NS0}.frame_cast{j} i\n'
            f'theorem frame_pack{j} (i : Fin 66) : Nat.ofDigits packBase (frameNatRow{j} i) = framePackedRow{j} i := by exact {NS0}.frame_pack{j} i\n'
            f'theorem frame_sum{j} (i : Fin 66) : (frameNatRow{j} i).sum = frameRowSum{j} i := by exact {NS0}.frame_sum{j} i\n')
    prelude += f'end {ns}\n'
    write('FrameBank', prelude, [ns+'.vpos0', ns+f'.vpos{count-1}', ns+'.frame_cast0', ns+f'.frame_pack{count-1}'])
    for j in range(count):
        source = f'import {prefix}.FrameBank\n'
        if j:
            source += f'import {prefix}.Weights.Weight{j-1:02d}\n'
        source += OPTIONS+f'namespace {ns}\nopen JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv\n'
        if not j:
            source += f'def ss0 : ZMod ww.p := {scalar[0]}\n'
        source += (f'def ss{j+1} : ZMod ww.p := {scalar[j+1]}\ndef weightNat{j} : ℕ := {weights[j]}\n'
            f'theorem coefficient{j} : ee.getD {j} 0 * ss{j} * (DD xx{j} * Di) = (weightNat{j} : ZMod ww.p) := by decide +kernel\n'
            f'theorem spos{j} : ss{j} * (denv xx{j} * iv (numv xx{j})) = ss{j+1} := by decide +kernel\nend {ns}\n')
        write(f'Weights.Weight{j:02d}', source, [ns+f'.coefficient{j}', ns+f'.spos{j}'])

    templates = ROOT/'lean'/Path(*PREFIX0.split('.'))
    for name in ['ActualLoop', 'PackBank']:
        source = (templates/(name+'.lean')).read_text()
        source = rename(source)
        source = re.sub(r'^#print axioms .*\n', '', source, flags=re.M)
        if name == 'PackBank':
            source = re.sub(r'^import .*\.Packs\.Pack\d+\n', '', source, flags=re.M)
        for j in range(count, 46):
            source = re.sub(r'    · change [^\n]+\n      exact (?:xpos|spos|vpos|coefficient|frame_cast|frame_pack|frame_sum)'+str(j)+r'(?: i)?\n', '', source)
            source = re.sub(r'  · change [^\n]+\n    exact (?:frame_cast|frame_pack|frame_sum)'+str(j)+r' i\n', '', source)
        for j in range(count+1, 47):
            source = re.sub(r'    · change [^\n]+\n      exact shape'+str(j)+r'\n', '', source)
        for stem, last in [('xx',47),('ss',47),('VV',47),('weightNat',46),('frameNatRow',46),('framePackedRow',46),('frameRowSum',46)]:
            first = count+1 if stem in ['xx','ss','VV'] else count
            for j in range(first, last):
                source = source.replace(', '+(f'(weightNat{j} : ZMod ww.p)' if stem=='weightNat' and name=='ActualLoop' else f'{stem}{j}'), '')
        source = source.replace('Fin 47', 'Fin SHAPE_FUEL')
        source = source.replace('Fin 46', f'Fin {count}').replace('Fin SHAPE_FUEL', f'Fin {count+1}')
        source = source.replace('j ≤ 46', f'j ≤ {count}').replace('j < 46', f'j < {count}')
        source = source.replace('    46 xs ss frames weights', f'    {count} xs ss frames weights')
        source = source.replace('    46 0', f'    {count} 0')
        source = source.replace('.Weights.Weight45', f'.Weights.Weight{count-1:02d}')
        audits = [ns+'.actual_matrix_sum'] if name=='ActualLoop' else [ns+'.'+x for x in ['all_frame_casts','all_frame_packs','all_frame_sums','actual_weight_casts']]
        write(name, source, audits)
    inverse = re.search(rf'namespace Packed811Order3Class{ci}\n.*?end Packed811Order3Class{ci}', text, re.S).group(0)
    write('Inverse', f'import {prefix}.System\n'+OPTIONS+inverse+'\n', [f'Packed811Order3Class{ci}.nonsingular'])
    with tempfile.TemporaryDirectory() as temporary:
        temp = Path(temporary)
        rows_export(certificate, temp, temp/'manifest.json')
        for item in json.loads((temp/'manifest.json').read_text())['modules']:
            source = rename(Path(item['path']).read_text()).replace('Fin 46', f'Fin {count}').replace('packBase 46 natWeights', f'packBase {count} natWeights')
            source = re.sub(r'^#print axioms .*\n', '', source, flags=re.M)
            label = item['module'].split('.')[-1]
            i = int(label[3:])
            write('Balances.'+label, source, [ns+f'.row_polynomial{i}'])
    source = rename((templates/'Actual.lean').read_text()).replace('Fin 46', f'Fin {count}').replace('66 46', f'66 {count}')
    source = re.sub(r'^#print axioms .*\n', '', source, flags=re.M)
    for stem in ['actual_matrix','actual_nonsingular','class_excluded','side_check']:
        source = source.replace(stem+'_0', stem+f'_{ci}')
    write('Actual', source, [ns+f'.actual_matrix_{ci}', ns+f'.actual_nonsingular_{ci}', ns+f'.class_excluded_{ci}'])
    manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1', kernel_checked=False,
        modules=modules, scope='fresh class-specific weights/output/inverse with typed46-frame cache reuse; not certified yet'), indent=2)+'\n')
    return len(modules)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--leaf', type=Path, required=True)
    parser.add_argument('--certificate', type=Path, required=True)
    parser.add_argument('--class-index', type=int, required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    args = parser.parse_args()
    print(export(args.leaf, args.certificate, args.class_index, ROOT, args.manifest))
