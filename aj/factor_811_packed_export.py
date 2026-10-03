"""Export a complete actual 8_11 orbit-witness leaf with L9 inverse checking.

Run under the repository memory guard with Sage. The kernel recomputes the
actual orbit matrix from the existing K811 source rows and proves its equality
to the supplied matrix. No native_decide or detached inverse-only result is
accepted. Class completeness and edge/orbit source bindings remain separate.
"""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'aj'))
sys.path.insert(0, str(ROOT / 'lean/gen/packed'))
from factor_811_syscert_export import export
from pilot import generate


def produce(cert, order, class_index):
    spec = importlib.util.spec_from_file_location('_811_existing_packed', ROOT/'lean/gen/packed/from_mincert.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    data = module.extract(cert, order, class_index)
    # Existing extractor's result is only a hint. The equality below upgrades
    # it by recomputing the actual Lean orbit witness, not trusting its scope.
    base_ns = 'JonesRec.Ore.Sys.K811Q2Order'+str(order)
    ns = base_ns+'Class'+str(class_index)
    packed_ns = 'Packed811Order'+str(order)+'Class'+str(class_index)
    lean = export(cert, order, class_index).replace(base_ns,ns)
    lean += '\n'+generate(data['A'],data['B'],data['p']).replace('import JonesRec.Ore.PackedNat\n','').replace('PackedPilot',packed_ns)
    ns = base_ns+'Class'+str(class_index)
    name = 'w'+str(class_index)
    cp = 'JonesRec.Ore.Check.K811.'
    is_cofactor = cert['orders'][str(order)]['operator']=='R'
    op = cp+'Rop' if is_cofactor else 'specAt 2 '+cp+'Ahat'
    coeff = cp+('coeff_Rop' if is_cofactor else 'coeff_specAt_Ahat')
    leading = cp+('Rop_exactOrd.2' if is_cofactor else 'specAt_lc')
    lean += f'''
namespace {ns}
open Matrix
 theorem actual_matrix_{class_index} : {name}.actualMatrix c sourceRows =
    {packed_ns}.A.map (Nat.cast : ℕ → ZMod {name}.p) := by decide +kernel
 theorem actual_nonsingular_{class_index} : ({name}.actualMatrix c sourceRows).det ≠ 0 := by
   rw [actual_matrix_{class_index}]
   exact {packed_ns}.nonsingular
 theorem class_excluded_{class_index} :
    ¬ HasPolySol ({op}) c.n c.k
      (c.ratio (List.replicate c.orbits.length 0) {name}.t0)
      (DOf c.g c.orbits (List.replicate c.orbits.length 0))
      (c.dcl (List.replicate c.orbits.length 0) {name}.t0) := by
   refine not_hasPolySol_of_witSideCheck c (by norm_num [c]) (by decide +kernel)
     ({op}) sourceRows ?_ ?_ {name} ?_ side_check_{class_index} actual_nonsingular_{class_index}
   · intro i _
     exact {coeff} i
   · exact {leading}
   · exact {packed_ns}.instFactPrimeP
 #print axioms class_excluded_{class_index}
end {ns}
'''
    # An anonymous generated Fact instance's Lean name is not stable.
    lean=lean.replace('exact '+packed_ns+'.instFactPrimeP','change Nat.Prime '+str(data['p'])+'; norm_num')
    return data, lean


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--certificate',default='out/mincert/8_11_g2_system.json')
    ap.add_argument('--order',type=int,choices=[1,2,3,11,12],required=True)
    ap.add_argument('--class-index',type=int,default=0)
    ap.add_argument('--output',required=True)
    ap.add_argument('--matrix-output',required=True)
    args=ap.parse_args()
    data,lean=produce(json.loads(Path(args.certificate).read_text()),args.order,args.class_index)
    Path(args.output).write_text(lean)
    Path(args.matrix_output).write_text(json.dumps(data)+'\n')
