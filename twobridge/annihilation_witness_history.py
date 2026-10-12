"""Reuse historical work only as untrusted, exactly rechecked witnesses."""
import json
from skein_store import digest


def historical_witnesses(store,trace,stored):
    with store.connect() as db:
        refs=list(db.execute("SELECT task FROM skein_bindings WHERE kind='H_certificate' ORDER BY created DESC"))
    for (parent,) in refs:
        design=store.get(parent,'input',0)
        if design is None or design.get('stored_H')!=stored:continue
        oldtrace=design.get('trace',{})
        if any(oldtrace.get(k)!=trace.get(k) for k in ('knot','U_polynomial_in_z','initial','q')):continue
        cert=store.get(parent,'H_certificate',0)
        if not cert or not cert.get('R'):continue
        witness={'schema':'historical-untrusted-orbit-witness-v1','parent':parent,
                 'stored_H':stored,'left_multiplier':cert['R'],
                 'historical_certificate_sha256':digest(cert)}
        saved=cert.get('orbit_witness')
        if saved is None:
            saved=[store.get(parent,'orbit',j) for j in range(len(cert['R']))]
            if any(r is None for r in saved):saved=None
        if saved is not None:witness['orbit_witness']=saved
        yield witness
