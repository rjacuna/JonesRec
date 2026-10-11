"""Independent receipt replay accepts a genuine certificate and rejects damage."""
from copy import deepcopy
from test_modular_green import trace,cert
from verify_modular_green import verify
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB

store=Store(DEFAULT_DB);task=digest({'test':'independent-Green-replay','trace':trace})
store.put(task,'result',0,trace)
receipt={'design':{'trace_task':task,'trace_sha256':digest(trace)},'certificate_found':True,'certificate':cert}
assert verify(receipt)['whole_rational_identity']
for kind in ('operator','left_multiplier','current_reciprocal_polynomials'):
    bad=deepcopy(receipt);bad['certificate'][kind][0]='('+bad['certificate'][kind][0]+')+1'
    try:verify(bad)
    except ValueError:pass
    else:raise AssertionError('corrupt certificate accepted: '+kind)
print('PASS independent verifier, literal right-factor binding, and three certificate corruption cases')
