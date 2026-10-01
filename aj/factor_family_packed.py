"""Export kernel-checked exclusion of an explicitly supplied operator space.

Basis format and sequence values are reduce_window's sparse integer Laurent-q
format. No factor-class completeness is claimed. Generated theorems assume
only that the supplied exact samples equal actualF at the required indices.
The polynomial matrix, modular specialization, packed inverse, and connection
to the actual operator residuals are all checked by Lean.
"""
import importlib.util
from pathlib import Path
import re
import math
from reduce_window import operator, residual


def _packed_module():
    path = Path(__file__).resolve().parents[1] / 'lean/gen/packed/pilot.py'
    spec = importlib.util.spec_from_file_location('_factor_packed_pilot', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _integer(n):
    return type(n) is int


def prepare(basis, indices, values, p, g):
    """Construct a polynomial residual minor and its modular inverse.

    Singularity raises instead of claiming that a family contains a factor.
    Primality is also proved afresh by norm_num in the generated Lean file.
    """
    if not basis or len(indices) != len(basis):
        raise ValueError('one selected row per basis operator is required')
    if any(not _integer(n) or n < 0 for n in indices) or len(set(indices)) != len(indices):
        raise ValueError('selected rows must be distinct nonnegative integers')
    if not _integer(p) or p < 2 or any(p % d == 0 for d in range(2, math.isqrt(p)+1)):
        raise ValueError('p must be prime')
    if not _integer(g) or g % p == 0:
        raise ValueError('sample q must be nonzero modulo p')
    if any(any(not isinstance(key,tuple) or len(key)!=3 or
                   any(not _integer(k) for k in key) or not _integer(c)
                   for key,c in op.items()) for op in basis):
        raise ValueError('operator terms must use integer keys and coefficients')
    ops = [operator(op) for op in basis]
    if any(not op for op in ops):
        raise ValueError('basis operators must be nonzero')
    needed = sorted({n+b for n in indices for op in ops for b, _, _ in op})
    if any(n not in values for n in needed):
        raise ValueError('missing exact sequence values')
    if any(not _integer(e) or not _integer(c) for n in needed for e,c in values[n].items()):
        raise ValueError('values must be integer Laurent polynomials')
    raw = [[residual(op, values, n) for op in ops] for n in indices]
    shifts = [max(0, -min((e for entry in row for e in entry), default=0)) for row in raw]
    matrix = [[{e+s:c for e,c in entry.items()} for entry in row] for s,row in zip(shifts,raw)]
    residues = [[sum(c*pow(g % p,e,p) for e,c in entry.items()) % p for entry in row] for row in matrix]
    inverse = _packed_module().inverse(residues,p)
    return dict(basis=ops,indices=list(indices),needed=needed,shifts=shifts,matrix=matrix,
                residues=residues,inverse=inverse,p=p,g=g % p)


def _sum(terms):
    return ' + '.join('('+term+')' for term in terms) or '0'


def _laurent(poly, variable='q'):
    return _sum(f'({c}) * {variable} ^ ({e} : ℤ)' for e,c in sorted(poly.items()) if c)


def _poly(poly):
    return _sum(f'({c}) * X ^ {e}' for e,c in sorted(poly.items()) if c)


def _vec(items):
    return '![' + ', '.join(items) + ']'


def _mat(rows):
    return '!![' + '; '.join(', '.join(row) for row in rows) + ']'


def generate(basis, indices, values, p, g, namespace='FactorFamilyPacked'):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', namespace):
        raise ValueError('namespace must be a simple Lean identifier')
    data = prepare(basis,indices,values,p,g)
    n = len(basis)
    packed = _packed_module().generate(data['residues'],data['inverse'],p)
    packed = packed.split('\n',1)[1]
    actions = [f'(fun (f : ℕ → RatFunc ℚ) (N : ℕ) => {_sum(f"({c}) * q ^ ({e} : ℤ) * (q^N)^{j} * f (N+{b})" for (b,j,e),c in sorted(op.items()))})'
               for op in data['basis']]
    operator_lists = ['[' + ', '.join(f'({b}, Polynomial.C (({c} : RatFunc ℚ) * q ^ ({e} : ℤ)) * Polynomial.X^{j})'
                       for (b,j,e),c in sorted(op.items())) + ']' for op in data['basis']]
    sample_cases = '\n'.join(f'  | {i} => {_laurent(values[i])}' for i in data['needed'])
    sample_lemmas = '\n'.join(f'  have hv{i} := hvalues {i} (by decide)' for i in data['needed'])
    hv_names = ','.join(f'hv{i}' for i in data['needed'])
    needed = '{'+','.join(map(str,data['needed']))+'}'
    return f'''import JonesRec.Ore.OperatorSpacePacked
import JonesRec.Ore.PolyAction
{packed}
namespace {namespace}
open Polynomial Matrix JonesRec.Ore.OperatorSpacePacked
noncomputable section
abbrev size := {n}
def q : RatFunc ℚ := RatFunc.X
def windows : Fin size → ℕ := {_vec([str(i) for i in indices])}
def scale : Fin size → RatFunc ℚ := {_vec([f'q^{s}' for s in data['shifts']])}
def basisAction : Fin size → (ℕ → RatFunc ℚ) → ℕ → RatFunc ℚ := {_vec(actions)}
def basis : Fin size → JonesRec.Ore.PolyAction.Op (RatFunc ℚ) := {_vec(operator_lists)}
theorem basisAction_eq_act (j : Fin size) (f : ℕ → RatFunc ℚ) (N : ℕ) :
    basisAction j f N = JonesRec.Ore.PolyAction.act q (basis j) f N := by
  fin_cases j <;> simp [basisAction,basis,JonesRec.Ore.PolyAction.act,JonesRec.Ore.PolyAction.termAct] <;> ring
def residual (c : Fin size → RatFunc ℚ) (f : ℕ → RatFunc ℚ) (N : ℕ) : RatFunc ℚ :=
  ∑ j, c j * basisAction j f N
def values : ℕ → RatFunc ℚ
{sample_cases}
  | _ => 0
def M : Matrix (Fin size) (Fin size) ℤ[X] := {_mat([[_poly(entry) for entry in row] for row in data['matrix']])}
def actualM (f : ℕ → RatFunc ℚ) : Matrix (Fin size) (Fin size) (RatFunc ℚ) :=
  fun i j => scale i * basisAction j f (windows i)

theorem actual_matrix (f : ℕ → RatFunc ℚ)
    (hvalues : ∀ N ∈ ({needed} : Finset ℕ), f N = values N) :
    actualM f = M.map polynomialToRatFunc := by
{sample_lemmas}
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualM,scale,windows,basisAction,M,polynomialToRatFunc,Matrix.map_apply,
      {hv_names},values,q,_root_.zpow_neg,zpow_natCast] <;>
    try simp only [map_ofNat,map_intCast]
  all_goals field_simp [RatFunc.X_ne_zero] <;> ring

theorem actual_residual (f : ℕ → RatFunc ℚ) (c : Fin size → RatFunc ℚ) :
    (actualM f).mulVec c = fun i => scale i * residual c f (windows i) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,actualM,residual,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem specialization : M.map (Polynomial.eval₂RingHom (Int.castRingHom (ZMod PackedPilot.p)) {data['g']}) =
    PackedPilot.A.map (Nat.cast : ℕ → ZMod PackedPilot.p) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [M,Matrix.map_apply,PackedPilot.A,PackedPilot.AR,PackedPilot.p] <;> decide +kernel

/-- Excludes every nonzero rational-q parameter vector in this supplied space.
No global right-factor coverage or minimality is asserted. -/
theorem family_excluded (f : ℕ → RatFunc ℚ)
    (hvalues : ∀ N ∈ ({needed} : Finset ℕ), f N = values N) :
    ∀ c : Fin size → RatFunc ℚ, c ≠ 0 → ∃ i, residual c f (windows i) ≠ 0 := by
  apply family_excluded_of_row_scaled_packed PackedPilot.p PackedPilot.base size {data['g']}
    M (actualM f) (actual_matrix f hvalues) PackedPilot.A PackedPilot.B PackedPilot.pa PackedPilot.pc
    specialization PackedPilot.packA PackedPilot.packB
  · intro i j
    exact lt_of_le_of_lt (Nat.mul_le_mul (PackedPilot.row_bound i) (PackedPilot.col_bound j)) (by decide +kernel)
  · exact PackedPilot.packed_product
  · exact actual_residual f

theorem operator_family_excluded (f : ℕ → RatFunc ℚ)
    (hvalues : ∀ N ∈ ({needed} : Finset ℕ), f N = values N) :
    ∀ c : Fin size → RatFunc ℚ, c ≠ 0 → ∃ i,
      (∑ j, c j * JonesRec.Ore.PolyAction.act q (basis j) f (windows i)) ≠ 0 := by
  simpa only [residual,basisAction_eq_act] using family_excluded f hvalues
end
end {namespace}
#print axioms {namespace}.operator_family_excluded
'''


if __name__ == '__main__':
    import argparse
    import json
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path, help='JSON: basis lists of [b,j,e,c], indices, values {N:{e:c}}, p, g')
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--namespace', default='FactorFamilyPacked')
    args = ap.parse_args()
    obj = json.loads(args.input.read_text())
    basis = []
    for terms in obj['basis']:
        op = {}
        for b,j,e,c in terms:
            key = (b,j,e)
            if key in op:
                raise ValueError('duplicate operator term')
            op[key] = c
        basis.append(op)
    values = {int(n): {int(e): c for e,c in terms.items()} for n,terms in obj['values'].items()}
    args.output.write_text(generate(basis,obj['indices'],values,obj['p'],obj['g'],args.namespace))
