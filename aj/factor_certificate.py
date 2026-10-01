"""Kernel-only certificates for discovered operators in a finite source space.

Run under Sage. Every proof retains the original all-index P F=0 premise.
This certifies selected operators, not completeness of the discovery space.
"""
from pathlib import Path
import subprocess
import tempfile
from sage.all import lcm
from factor_discovery import _divide
from reduce_sage import coefficients, polynomial_rows, K, R
from reduce_window import operator, multiply, prepare_reduction, lean_reduction


def residual_identity(P, G, recurrence):
    """Clear R G=U P exactly, returning polynomial T G=Unew P."""
    P, G, recurrence = map(operator, (P, G, recurrence))
    if not P or not G or not recurrence:
        raise ValueError('nonzero operators required')
    quotient, rem = _divide(coefficients(multiply(recurrence, G)), coefficients(P))
    if rem:
        raise ValueError('supplied recurrence does not annihilate the candidate modulo P')
    denominator = R(lcm([z.denominator() for z in quotient]))
    polynomials = [R(K(denominator)*z) for z in quotient]
    scalar = lcm([c.denominator() for p in [denominator]+polynomials for c in p.coefficients()])
    U = polynomial_rows([scalar*p for p in polynomials])
    D = polynomial_rows([scalar*denominator])
    T = multiply(D, recurrence)
    if multiply(T,G) != multiply(U,P):
        raise ArithmeticError('candidate cleared Ore identity failed')
    return T, U


def certificate_for_candidate(P, G, recurrence, value, namespace='DiscoveredAnnihilator'):
    """Generate all-index proof and exact sample obligations for one candidate.

    value(n) returns an integer Laurent polynomial, raising LookupError when
    unavailable. Kernel checking never uses Sage evaluation as a proof.
    """
    T,U = residual_identity(P,G,recurrence)
    d=max(b for b,j,e in T)
    leading=[(j,e) for b,j,e in T if b==d]
    start=(max(e for j,e in leading)-min(e for j,e in leading)+1
           if len({j for j,e in leading})>1 else 0)
    indices=sorted({n+b for n in range(start+d) for b,j,e in G})
    values={n:value(n) for n in indices}
    check=prepare_reduction(P,T,G,values,multiplier=U,pointwise=True)
    source=lean_reduction(P,T,G,values,namespace=namespace,multiplier=U,pointwise=True)
    return dict(source=source, check=check, values=values, T=T, U=U,
                scope='candidate all-index annihilation only; no factor-cover/minimality claim')


def check_and_publish(source, destination=None):
    """Publish only after Lean accepts the generated kernel proof."""
    root=Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix='jr-discovery-cert-') as tmp:
        path=Path(tmp)/'Candidate.lean';path.write_text(source)
        proc=subprocess.run(['lake','env','lean',str(path)],cwd=root/'lean',
                            capture_output=True,text=True)
        log=proc.stdout+proc.stderr
        if proc.returncode or 'sorryAx' in log:
            raise RuntimeError('Lean rejected candidate certificate:\n'+log)
    if destination is not None:
        destination=Path(destination)
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_text(source)
