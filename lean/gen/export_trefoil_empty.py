"""Reproduce trefoil data for the kernel-checked empty-skein certificate.

Run from any directory: sage -python lean/gen/export_trefoil_empty.py --check
Sage generates candidate orbit data; Lean independently proves all identities.
Historical validation flags in the source record are never consumed.
"""
import argparse
import ast
import hashlib
import json
import sys
from pathlib import Path
from sage.all import matrix, vector

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / 'twobridge'))
from quantum_longitude import oriented_longitude, K, FM, tm, M, semilinear_apply
from twist52_pipeline import mirror_coefficient

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check', action='store_true', help='compare without writing')
args = parser.parse_args()
source = root / 'aj/data/stored_A_longitude_3_1_981d64c798c7922e.json'
r = json.loads(source.read_text())
stored = r['design']['stored_A']
if stored['revision'] != 335 or stored['order'] != 2:
    raise ValueError('This proof module imports trefoil revision 335, order 2')
if r['design']['calibration']['mirror'] is not True:
    raise ValueError('The proof uses the recorded mirrored longitude')
if any(len(term) != 4 or not 0 <= term[0] <= 2 for term in stored['coefficients']):
    raise ValueError('Malformed or out-of-range stored operator term')
U = matrix(K, r['matrix_source']['U'])
V = matrix(K, r['matrix_source']['V'])
if U.dimensions() != (2, 2) or V.dimensions() != (2, 2):
    raise ValueError('Expected rank-two peripheral matrices')
longitude = oriented_longitude(U, V, -1, -1)
D = longitude.apply_map(mirror_coefficient) / (-(tm**-2*M-tm**2/M)/(M-1/M))
if D != matrix(FM, r['forward_action']):
    raise ValueError('Recorded forward action differs from the imported U/V')
w = [vector(FM, [1, 0])]
for _ in range(2):
    w.append(semilinear_apply(D, w[-1], -1))
a = [sum(FM(c)*tm**(-4*(e-j))*M**(2*j)
         for b, j, e, c in stored['coefficients'] if b == k) for k in range(3)]
if sum((a[k]*w[k] for k in range(3)), vector(FM, 2)) != 0:
    raise ValueError('Generated candidate residual is nonzero')
d = {'U': r['matrix_source']['U'], 'V': r['matrix_source']['V'],
     'E': r['forward_action'], 'stored': stored,
     'witness': [[str(c) for c in v] for v in w],
     'coefficients': [str(c) for c in a]}
def expr(s,denfactor=False):
 s=s.replace('^','**');node=ast.parse(s,mode='eval').body
 def go(n):
  if isinstance(n,ast.Name):return {'t':'(t:K)','M':'(m:K)','x':'x'}[n.id]
  if isinstance(n,ast.Constant):return str(n.value)
  if isinstance(n,ast.UnaryOp):return '(-'+go(n.operand)+')'
  if isinstance(n,ast.BinOp):
   op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/',ast.Pow:'^'}[type(n.op)]
   return '('+go(n.left)+op+go(n.right)+')'
  raise ValueError(ast.dump(n))
 return go(node)
def matrix(rows):return '!!['+';\n    '.join(', '.join(expr(c) for c in row) for row in rows)+']'
def vec(row):return '!['+', '.join(expr(c) for c in row)+']'
header=f'''import JonesRec.SkeinUV.PeripheralAnnihilation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Imported trefoil peripheral data and stored operator revision 335.
Source: {source.relative_to(root)}
SHA256: {hashlib.sha256(source.read_bytes()).hexdigest()}
The geometry/orientation of these U/V matrices is an input boundary.
The rational-function identities below are checked by Lean, not by the
source record's historical certification flags.
-/
namespace JonesRec.SkeinUV.Instances.TrefoilEmpty
open Matrix PeripheralAnnihilation AnnihilationCertificate
noncomputable section
variable {{K : Type*}} [Field K]
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def rawU (t x : K) : Matrix (Fin 2) (Fin 2) K :=
  {matrix(d['U']).replace('(t:K)','t')}

def rawV (t x : K) : Matrix (Fin 2) (Fin 2) K :=
  {matrix(d['V']).replace('(t:K)','t')}

def U (t m : Kˣ) := rawU (t:K)⁻¹ (-((m:K)+(m:K)⁻¹))
def V (t m : Kˣ) := rawV (t:K)⁻¹ (-((m:K)+(m:K)⁻¹))
def actionMatrix (t m : Kˣ) := preparedForward t m true (U t m) (V t m)

def storedTerms : List Term := [
  '''+',\n  '.join('⟨'+','.join(map(str,r))+'⟩' for r in d['stored']['coefficients'])+''']

def coeff (t m : Kˣ) : Fin 3 → K := coefficients t m storedTerms 2

def expectedMatrix (t m : Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  '''+matrix(d['E'])+'''

def expectedCoeff (t m : Kˣ) : Fin 3 → K :=
  '''+vec(d['coefficients'])+'''

def witness (t m : Kˣ) : Witness K 2 2 := ⟨!['''+',\n    '.join(vec(r) for r in d['witness'])+''']⟩

end
end JonesRec.SkeinUV.Instances.TrefoilEmpty
'''
p = root / 'lean/JonesRec/SkeinUV/Instances/TrefoilEmptyData.lean'
if args.check:
    if p.read_text() != header:
        raise SystemExit('Generated data differ: rerun without --check and recheck Lean')
    print('Trefoil source, U/V, stored terms and all orbit data match the Lean import')
else:
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(header)
    print(p)
