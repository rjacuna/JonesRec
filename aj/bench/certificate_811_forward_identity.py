"""Exact leading-term proof for the stored 8_11 forward identity.

This proves that solving for F(n) introduces no singular natural source
index. It does not prove the resulting symbolic sum identity or annihilation.
Run through aj/memory_guard.py; no finite fields or Jones samples are used.
"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'out/qholo/8_11_ahat.json'
OUT = ROOT / 'out/qholo/811_direct_symbolic'


def main():
    raw = SOURCE.read_bytes()
    data = json.loads(raw)
    rows = data['coefficients']
    assert max(b for b, j, e, c in rows) == 13
    top = [(j, e, c) for b, j, e, c in rows if b == 13]
    assert len({(j, e) for j, e, c in top}) == len(top)
    assert all(c != 0 and isinstance(c, int) for j, e, c in top)
    assert (114, 638, 8) in top
    assert all(j <= 114 and e <= 638 for j, e, c in top)
    assert all(e < 638 for j, e, c in top if (j, e) != (114, 638))
    # For s >= 0, every other exponent e+j*s < 638+114*s.
    # Hence the substituted integer Laurent polynomial has leading coefficient 8.
    report = dict(
        status='exact_leading_term_envelope_checked',
        source_sha256=hashlib.sha256(raw).hexdigest(),
        stored_sequence='F(s)=J(s+1)',
        stored_Q_action='(QF)(s)=q^s F(s)',
        order=13,
        raw_operator_terms=len(rows),
        top_coefficient_terms=len(top),
        distinguished_monomial=dict(coefficient=8, q_exponent=638, Q_exponent=114),
        other_terms_q_exponent_strictly_less_than=638,
        all_terms_Q_exponent_at_most=114,
        minimum_exponents=dict(q=min(e for j,e,c in top), Q=min(j for j,e,c in top)),
        consequence='For every integer s>=0, a13(q,q^s) has unique leading term 8*q^(638+114*s) and is nonzero.',
        forward_identity_domain='n>=13, with s=n-13',
        symbolic_sum_identity_proved=False,
        ann_all_proved=False,
        kernel_checked=False,
    )
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT/'leading_envelope.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
