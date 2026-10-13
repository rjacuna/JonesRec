"""H may have a zero on the orbit; only the residual recurrence must propagate."""
import json
import tempfile
from contextlib import ExitStack
from pathlib import Path
from unittest.mock import patch

from annihilation_trace import ForwardTrace
import certify_stored_annihilation as core
import verify_stored_annihilation as verifier
from skein_store import digest
from trefoil_pipeline import ROOT


def check():
    fixture = json.loads(next((ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json')).read_text())
    trace = fixture['design']['trace']
    original = fixture['design']['stored_H']
    S = ForwardTrace(trace['U_polynomial_in_z'], trace['initial'])
    R = list(map(S.K, fixture['H_certificate']['R']))
    # Hnew = (s-1) H. Rnew Hnew = E R H, since multiplying on the
    # right twists (s-1) by the corresponding shift. Every denominator
    # q^i*s-1 in Rnew has i>=1 and is nonzero at all s=q^k, k>=0.
    multiplier = [S.K(0)]+[S.shift(c)/(S.q**(i+1)*S.s-1) for i, c in enumerate(R)]
    rows = [[b, j+1, e, c] for b, j, e, c in original['coefficients']]
    rows += [[b, j, e, -c] for b, j, e, c in original['coefficients']]
    stored = dict(original, coefficients=rows)
    with tempfile.TemporaryDirectory() as directory, ExitStack() as patches:
        directory = Path(directory)
        witness = directory/'witness.json'
        witness.write_text(json.dumps({'stored_H':stored, 'left_multiplier':list(map(str,multiplier))}))
        def export(name, data):
            path = directory/(name+'_'+digest(data)+'.json')
            path.write_text(json.dumps(data))
            return str(path)
        def get_operator(knot, kind, *, revision=None):
            return stored if kind == 'C' else fixture['design']['stored_A']
        patches.enter_context(patch.object(core, 'DEFAULT_DB', directory/'facts.sqlite'))
        patches.enter_context(patch.object(core, 'load', lambda *args: trace))
        patches.enter_context(patch.object(core, 'immutable_export', export))
        for module in (core, verifier):
            patches.enter_context(patch.object(module, 'stored_operator', get_operator))
        result = core.run('3_1', witness=str(witness))
        assert verifier.verify_payload(result, rebuild_geometry=False)['stored_A_in_Ann_J']
        state = S
        H = [sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in rows if b == i)
             for i in range(stored['order']+1)]
        certificate = result['H_certificate']
        assert state.at(H[-1], 0) == 0
        assert certificate['stored_H_annihilates_actual_C']
        assert all(v == '0' for v in certificate['actual_C_initial_residuals'])
        assert 'numerator' in certificate['regularity']['R_leading']
        assert 'numerator' not in certificate['regularity']['H_leading']
        # A pole in H itself is still forbidden: dropping its leading
        # numerator check must not drop denominator regularity.
        try:
            state.regular(1/(state.s-1))
        except ValueError:
            pass
        else:
            raise AssertionError('accepted an undefined H coefficient')
    print('PASS H-leading zero accepted by full certificate and independent replay; coefficient poles remain rejected', flush=True)


if __name__ == '__main__':
    check()
