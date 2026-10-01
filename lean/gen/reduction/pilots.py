"""Regenerate the finite-window reduction pilots (plain Python)."""
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'aj'))
from reduce_window import multiply, lean_reduction
from reduce_search import reduce_candidates, lean_chain


def cases():
    B = {(1, 0, 0): 1, (0, 0, 1): -1}
    E2 = {(1, 0, 0): 1, (0, 0, 0): -2}
    return {
        'Planted': (E2, B, {0: {0: 1}, 1: {1: 1}}),
        'Delayed': (multiply({(0, 1, 0): 1, (0, 0, 5): -1}, E2), B,
                    {6: {6: 1}, 7: {7: 1}}),
        'Laurent': (multiply({(0, 1, -3): 1, (0, 0, 2): -1}, E2),
                    {(1, 0, 0): 1, (0, 0, -1): -1}, {6: {-6: 1}, 7: {-7: 1}}),
        'Single': (multiply({(0, 2, -1): 1, (0, 2, 0): 1}, E2), B,
                   {0: {0: 1}, 1: {1: 1}}),
        'OrderZero': ({(0, 0, 0): 1}, B, {}),
    }


if __name__ == '__main__':
    out = ROOT / 'lean/JonesRec/Ore/Check/Reduction'
    out.mkdir(parents=True, exist_ok=True)
    for name, (T, B, values) in cases().items():
        (out / (name + '.lean')).write_text(lean_reduction(
            multiply(T, B), T, B, values, namespace='Reduction' + name))

    # Two dependent reductions: only the initial recurrence is assumed.
    B = {(1, 0, 0): 1, (0, 0, 1): -1}
    T = {(1, 0, 0): 1, (0, 0, 0): -2}
    L = multiply({(0, 1, 0): 1, (0, 0, 3): -1}, T)
    middle = multiply(T, B)
    P = multiply(L, middle)
    def oracle(op):
        if op == P: yield L, middle
        elif op == middle: yield T, B
    vals = {n: {n: 1} for n in range(4, 7)}
    chain = reduce_candidates(P, vals, oracle)
    (out / 'Chain.lean').write_text(lean_chain(chain, vals))

    # Nonmonic candidate: D P = T B clears a rational left quotient.
    # Data are deterministic and independently checked by the exporter.
    G = B
    Bnon = multiply({(0, 1, 0): 1, (0, 0, 0): 1}, G)
    D = {(0, 2, 1): 1, (0, 1, 1): 1, (0, 1, 0): 1, (0, 0, 0): 1}
    Tnon = {(1, 1, 0): 1, (1, 0, 0): 1, (0, 1, 1): -2, (0, 0, 0): -2}
    (out / 'Nonmonic.lean').write_text(lean_reduction(
        multiply(T, G), Tnon, Bnon, {1: {1: 1}, 2: {2: 1}},
        namespace='ReductionNonmonic', scale=D))

    # An already minimal input: no descent and a separate nonzero value.
    Bfirst = {(1, 0, 0): 1, (0, 1, -1): -2}
    firstvals = {5: {10: 3}}
    first = reduce_candidates(Bfirst, firstvals, lambda _: [])
    (out / 'AlreadyMinimal.lean').write_text(lean_chain(first, firstvals, 'AlreadyMinimal'))
