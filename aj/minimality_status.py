"""Verdicts for a search that has no all-index annihilation verifier.

The operator store's ``valid`` flag records finite-window checks. Completing
all factor exclusions is conditional progress, not a minimality certificate
for the independently defined Jones sequence.
"""


def verdict(open_orders, issues, factor_tests):
    complete = bool(factor_tests and not issues and not open_orders)
    if issues:
        status = "CHECK"
    elif not factor_tests:
        status = "not tested"
    elif complete:
        status = "CONDITIONAL (annihilation unproved)"
    else:
        status = "open orders {%s}" % ", ".join(str(m) for m in open_orders)
    return {
        "status": status,
        "order_exclusions_complete": complete,
        "certified_minimal": False,
        "annihilation_proved": False,
        "proof_scope": "factor exclusions conditional on all-index annihilation; finite windows do not prove it",
    }
