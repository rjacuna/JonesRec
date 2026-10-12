"""Replay stored 4_1/5_2 H certificates over QQ(t), with geometric bindings."""
import hashlib
import json
import sqlite3
from pathlib import Path
from sage.all import QQ, PolynomialRing, matrix
from skein_store import Store, digest
from trefoil_pipeline import ROOT, DEFAULT_DB
from figure_eight_pipeline import immutable_export
from newton_trace_intertwiner import NewtonTraceSystem, check_uniform_Newton_identity
from figure_eight_c_trace_solution import load_trace as load41
from twist52_c_trace_solution import load_trace as load52


def run(knot):
    if knot not in ('4_1','5_2'): raise ValueError('unsupported knot')
    filename, loader = (('figure_eight_C_trace_solution_0bb6d19ec10a2a6c.json',load41)
                        if knot=='4_1' else ('twist52_C_trace_solution_1533e619eb16967f.json',load52))
    record=json.loads((ROOT/'aj/data'/filename).read_text())
    raw, dependencies=loader(Store(DEFAULT_DB))
    assert raw==record['input_U' if knot=='4_1' else 'input_geometric_U']
    assert dependencies==record['dependencies']
    with sqlite3.connect((ROOT/'out/jonesrec_ops.sqlite').as_uri()+'?mode=ro',uri=True) as db:
        revision,order,rows=db.execute('SELECT id,ord,coeffs FROM ops WHERE knot=? AND kind=\'C\' '
                                      'ORDER BY valid DESC,ord,terms,id DESC LIMIT 1',(knot,)).fetchone()
    stored={'revision':revision,'order':order,'coefficients':json.loads(rows)}
    T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();q=t**-4
    P=PolynomialRing(T,'s');K=P.fraction_field();s=K.gen()
    H=[sum(K(c)*q**e*s**j for b,j,e,c in stored['coefficients'] if b==i) for i in range(order+1)]
    monic=[c/H[-1] for c in H]
    assert monic==list(map(K,record['operator_coefficients']))
    Z=PolynomialRing(T,'z');U=matrix(Z,record['U_polynomial_in_z']);rank=U.nrows()
    degree=int(max(c.degree() for c in U.list()))
    Uj=[matrix(K,rank,rank,lambda i,j:U[j,i][h]) for h in range(degree+1)]
    F=(matrix(K,rank,1,record['vector_Newton_coefficients']) if knot=='4_1'
       else matrix(K,record['embedding_A']))
    system=NewtonTraceSystem(Uj,H,q,t**-2,s)
    delta=-t**2-t**-2
    checked=system.certify(F,[delta**i for i in range(rank)])
    check_uniform_Newton_identity()
    # Changing the actual scalar operator must break the rational identity.
    corrupted=list(H);corrupted[0]+=1
    assert NewtonTraceSystem(Uj,corrupted,q,t**-2,s).residual(F)!=0
    design={'schema':'small-knot-stored-H-symbolic-replay-v1','knot':knot,'stored_H':stored,
            'certificate_sha256':digest(record),'dependencies':dependencies,
            'sources':{name:hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                       for name in ('check_small_stored_H.py','newton_trace_intertwiner.py',
                                    'figure_eight_c_trace_solution.py','twist52_c_trace_solution.py')}}
    task=digest(design)
    result={'task':task,'design':design,'checks':checked,'stored_operator_matches':True,
            'stored_H_annihilates_actual_C':True,'symbolic_t':True,
            'corrupt_stored_operator_rejected':True,'lean_certified':False,
            'scope':'inverse-Habiro trace system with geometric input and ambient initial vector; no ordinary-boundary H membership asserted'}
    store=Store(DEFAULT_DB);store.put(task,'input',0,design);store.put(task,'result',0,result)
    print('SAVED',immutable_export('stored_H_'+knot+'_symbolic',result),flush=True)
    return result


if __name__=='__main__':
    run('4_1');run('5_2')
