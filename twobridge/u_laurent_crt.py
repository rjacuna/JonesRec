"""Deterministic symbolic-A CRT for integral Laurent diagram contractions.

With c crossings a complete smoothing has at most 2c edge-carrying loops.
Thus coefficient l1 mass <= 2^(3c+l0)*||framing_factor||_1. This deliberately
coarse cancellation-free bound avoids a second connectivity contraction.
"""
from sage.all import previous_prime
from parallel_backend import ordered_map
from skein_store import digest
from u_laurent_engine import evaluate, decode, encode, VERSION


def coefficient_bound(spec):
    c = len(spec['order'])
    l0 = sum(tuple(w) == (0, 0) for w in spec['loops'])
    mass = sum(abs(row[4]) for row in spec['factor'])
    return (1 << (3*c+l0))*mass


def reconstruct(spec, store=None, compilation=None, max_states=100000, progress=False):
    bound = coefficient_bound(spec)
    design = {'schema': VERSION+'-integer-CRT', 'diagram': digest(spec),
              'compilation': compilation, 'coefficient_bound': str(bound),
              'bound_lemma': '2^c smoothings; <=2c edge loops; l0 initial trivial loops'}
    task = digest(design)
    if store:
        store.put(task, 'input', 0, design)
        old = store.get(task, 'result', 0)
        if old is not None:
            return decode(old['polynomial']), old
    modulus = 1; residue = {}; prime = 536870909; fibers = []
    planned=[]; planned_modulus=1
    while planned_modulus <= 2*bound:
        planned.append(int(prime)); planned_modulus*=int(prime)
        prime=int(previous_prime(prime))
    def fiber(prime):
        field_task = digest({'CRT': task, 'prime': int(prime)})
        if store:
            store.put(field_task, 'input', 0, {'CRT': task, 'prime': int(prime)})
        old = store.get(field_task, 'result', 0) if store else None
        if old is None:
            values, stats = evaluate(spec, store, field_task, prime=int(prime),
                                     max_states=max_states, progress=progress)
        else:
            values = decode(old['polynomial'])
        return field_task,encode(values)
    records = ordered_map('primes',fiber,planned,key=task)
    for prime,(field_task,encoded) in zip(planned,records):
        values = decode(encoded)
        inverse = pow(modulus % int(prime), -1, int(prime))
        residue = {m: residue.get(m, 0)+modulus*((values.get(m, 0)-residue.get(m, 0))*inverse % int(prime))
                   for m in residue.keys() | values.keys()}
        modulus *= int(prime); fibers.append(field_task)
        if store:
            store.put(task, 'CRT_prefix', len(fibers),
                      {'modulus': str(modulus), 'fibers': list(fibers), 'polynomial': encode(residue)})
    answer = {m: (c if c <= modulus//2 else c-modulus) for m, c in residue.items()}
    answer = {m: c for m, c in answer.items() if c}
    if any(abs(c) > bound for c in answer.values()):
        raise ValueError('CRT result violates coefficient bound')
    result = {'polynomial': encode(answer), 'modulus': str(modulus), 'bound': str(bound),
              'prime_count': len(fibers), 'fibers': fibers, 'symbolic_A': True,
              'deterministic_integer_reconstruction': True}
    if store:
        store.put(task, 'result', 0, result)
    return answer, result
