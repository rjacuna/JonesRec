"""Generate a packed inverse certificate for a reproducible dense matrix.

python3 lean/gen/packed/pilot.py --size 12 --output /tmp/PackedPilot.lean
Input --data JSON may instead supply p, A, B (a proposed inverse).
The generator is untrusted; every arithmetic check is decide +kernel.
"""
from pathlib import Path
import argparse
import json
import random


def inverse(A, p):
    n = len(A)
    rows = [[x % p for x in row] + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    for k in range(n):
        piv = next((i for i in range(k, n) if rows[i][k]), None)
        if piv is None: raise ValueError('singular')
        rows[k], rows[piv] = rows[piv], rows[k]
        v = pow(rows[k][k], -1, p)
        rows[k] = [v * x % p for x in rows[k]]
        for i in range(n):
            if i == k: continue
            c = rows[i][k]
            rows[i] = [(x - c * y) % p for x, y in zip(rows[i], rows[k])]
    return [row[n:] for row in rows]


def generate(A, B, p):
    n = len(A)
    if n == 0 or len(B) != n or any(len(row) != n for row in A + B):
        raise ValueError('positive square matrices required')
    if p < 2 or any(not isinstance(x, int) or not 0 <= x < p for row in A + B for x in row):
        raise ValueError('entries must be canonical natural residues')
    bound = n * (p - 1) ** 2
    base = 1 << bound.bit_length()
    def pack(row):
        v = 0
        for x in reversed(row): v = x + base * v
        return v
    pa = [pack(row) for row in A]
    pc = [pack(list(reversed(col))) for col in zip(*B)]
    return f'''import JonesRec.Ore.PackedNat
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace PackedPilot
open JonesRec.Ore.PackedNat
abbrev n := {n}
abbrev p := {p}
abbrev base := {base}
def AR : List (List ℕ) := {A}
def BR : List (List ℕ) := {B}
def A : Matrix (Fin n) (Fin n) ℕ := fun i j => (AR.getD i []).getD j 0
def B : Matrix (Fin n) (Fin n) ℕ := fun i j => (BR.getD i []).getD j 0
def pa : Fin n → ℕ := fun i => ({pa} : List ℕ).getD i 0
def pc : Fin n → ℕ := fun i => ({pc} : List ℕ).getD i 0
instance : Fact p.Prime := ⟨by norm_num [p]⟩
theorem packA : ∀ i, pa i = Nat.ofDigits base (List.ofFn (A i)) := by decide +kernel
theorem packB : ∀ j, pc j = Nat.ofDigits base (List.ofFn (fun i => B i j)).reverse := by decide +kernel
theorem row_bound : ∀ i, (List.ofFn (A i)).sum ≤ {n * (p - 1)} := by decide +kernel
theorem col_bound : ∀ j, maxCoeff (List.ofFn (fun i => B i j)).reverse ≤ {p - 1} := by decide +kernel
theorem packed_product : ∀ i j, (pa i * pc j / base ^ (n - 1)) % base % p =
    (1 : Matrix (Fin n) (Fin n) ℕ) i j % p := by decide +kernel
theorem nonsingular : (A.map (Nat.cast : ℕ → ZMod p)).det ≠ 0 := by
  apply det_ne_zero_of_packed p base n A B pa pc packA packB
  · intro i j
    exact lt_of_le_of_lt (Nat.mul_le_mul (row_bound i) (col_bound j)) (by decide +kernel)
  · exact packed_product
#print axioms nonsingular
end PackedPilot
'''


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--size', type=int, default=12)
    ap.add_argument('--prime', type=int, default=89)
    ap.add_argument('--data', type=Path)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    if args.data:
        data = json.loads(args.data.read_text()); A, B, p = data['A'], data['B'], data['p']
    else:
        rng = random.Random(20261001); p = args.prime
        while True:
            A = [[rng.randrange(p) for _ in range(args.size)] for _ in range(args.size)]
            try: B = inverse(A, p); break
            except ValueError: pass
    args.output.write_text(generate(A, B, p))
