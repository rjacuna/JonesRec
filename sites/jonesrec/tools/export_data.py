"""Export the exact outputs used in JonesRec's knot explorer.

Run with `sage -python sites/jonesrec/tools/export_data.py` from a checkout
with JonesRec installed and its sequence and operator databases available.
"""
import json
from pathlib import Path

from sage.all import latex
from jonesrec import Knot


KNOT_NAMES = {
    "3_1": "Trefoil",
    "4_1": "Figure-eight",
    "5_2": "Three-twist knot",
    "6_1": "Stevedore knot",
}


def sequence_examples(sequence, accessor, setup):
    start = sequence.start
    # C(k) fills the entire prefix by exact Habiro inversion. Asking for the
    # largest k first lets the other examples reuse those values.
    sequence(start + 5)
    return [
        {
            "index": n,
            "code": f"{setup}\n{accessor} = K.{accessor}()\n{accessor}({n})",
            "text": str(sequence(n)),
            "latex": str(latex(sequence(n))),
        }
        for n in range(start, start + 6)
    ]


def record(knot_id, name):
    knot = Knot(knot_id)
    setup = f"from jonesrec import Knot\n\nK = Knot('{knot_id}')"
    jones = knot.J()
    habiro = knot.C()
    operator = knot.operator("A")
    op_setup = f"{setup}\nL = K.operator('A')"
    # The native display tower is a polynomial in E, then Q, with Laurent
    # polynomials in q at the leaves. Count nonzero monomials at the leaves.
    monomials = sum(
        len(q_polynomial.dict())
        for coefficient in operator.coefficients()
        for q_polynomial in coefficient.dict().values()
    )
    metadata = operator.metadata
    residuals = operator(jones).values(1, 5)
    if residuals != [0, 0, 0, 0]:
        raise ValueError(f"Stored operator has a nonzero Jones residual for {knot_id}")
    return {
        "id": knot_id,
        "name": name,
        "crossings": int(knot_id.split("_")[0]),
        "plotCode": f"{setup}\nK.plot()",
        "jones": sequence_examples(jones, "J", setup),
        "habiro": sequence_examples(habiro, "C", setup),
        "operator": {
            "order": int(operator.order()),
            "monomials": monomials,
            "revision": int(metadata["revision"]),
            "code": f"{op_setup}\nprint(L.summary())",
            "text": str(operator.summary()),
            "fullCode": f"{op_setup}\nL",
            "fullText": str(operator),
            "residualCode": f"{op_setup}\nJ = K.J()\nL(J).values(1, 5)",
            "residualText": str(residuals),
            "coefficients": [
                {"degree": i, "code": f"{op_setup}\nL[{i}]", "text": str(coefficient)}
                for i, coefficient in enumerate(operator.coefficients())
            ],
        },
    }


def main():
    records = {knot_id: record(knot_id, name) for knot_id, name in KNOT_NAMES.items()}
    output = Path(__file__).resolve().parents[1] / "dist/assets/data/knots.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    for knot_id, example in records.items():
        operator = example["operator"]
        print(f"{knot_id}: order {operator['order']}, {operator['monomials']} monomials")


if __name__ == "__main__":
    main()
