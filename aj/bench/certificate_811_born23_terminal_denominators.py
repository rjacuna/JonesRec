#!/usr/bin/env sage
"""Factor retained original rational denominators on the actual terminal face.

This records exact QQ polynomial factorization and does not assert genericity
at all sequence indices. Original preproduct guards remain separate.
"""
import hashlib
import json
from pathlib import Path

from sage.all import QQ, PolynomialRing

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "aj/bench/fixtures/8_11_born23_original_scalar_source.json"
OUTPUT = ROOT / "out/holonomic_source/parallel_811/actual_born23_terminal_denominator_factors.json"


def main():
    raw = SOURCE.read_bytes()
    artifact = json.loads(raw)
    ring = PolynomialRing(QQ, names=("v", "N"))
    v, N = ring.gens()

    def polynomial(encoded):
        p = ring.zero()
        for e, a, b in encoded:
            if len(e) != 5 or e[4]:
                raise ValueError("Unexpected original variable")
            p += QQ(int(a)) / int(b) * v ** int(e[0]) * N ** (int(e[1]) + 2 * int(e[2]))
        return p

    def encode(p):
        return [[list(e), str(c.numerator()), str(c.denominator())]
                for e, c in sorted(p.dict().items())]

    records = []
    seen = {}
    for key, identity in artifact["identities"].items():
        polys = [identity["denominator"], *[t["denominator"] for t in identity["original_rational_terms"]]]
        factors = []
        for encoded in polys:
            p = polynomial(encoded)
            if not p:
                raise ValueError("An original scalar denominator vanishes identically at the terminal face")
            factorization = p.factor()
            assert ring(factorization) == p
            terms = [{"polynomial": encode(f), "power": int(k), "display": str(f)}
                     for f, k in factorization]
            for f, k in factorization:
                seen[str(f)] = encode(f)
            factors.append({"polynomial": encode(p), "unit": str(factorization.unit()),
                            "factors": terms, "replay_exact": True,
                            "at_N_one_nonzero_polynomial": bool(p(N=1))})
        records.append({"original_scalar_index": int(key), "common": factors[0],
                        "rational_denominators": factors[1:]})
    report = {"schema": 1, "original_source_sha256": artifact["original_source_sha256"],
              "source_subset_sha256": hashlib.sha256(raw).hexdigest(),
              "terminal_substitution": {"X1": "N^2", "X2": "1"},
              "records": records, "distinct_factors": seen,
              "every_factorization_replayed_exactly": True,
              "original_preproduct_guards_not_asserted_nonzero": True,
              "kernel_genericity_checked": False, "ann_all_proved": False}
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"output": str(OUTPUT), "distinct_factors": list(seen),
                      "at_N_one_all_original_denominators_nonzero_polynomials":
                      all(r["common"]["at_N_one_nonzero_polynomial"] and
                          all(p["at_N_one_nonzero_polynomial"] for p in r["rational_denominators"])
                          for r in records)}))


if __name__ == "__main__":
    main()
