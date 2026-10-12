"""The certificate-producing search cannot accept a wrong initial vector."""
import json
from sage.all import QQ,PolynomialRing,matrix
from trefoil_pipeline import ROOT
from newton_trace_intertwiner import NewtonTraceSystem

T=PolynomialRing(QQ,'t').fraction_field();t=T.gen();q=t**-4
P=PolynomialRing(T,'s');K=P.fraction_field();s=K.gen()
Z=PolynomialRing(T,'z');delta=-t**2-t**-2
for filename in ('figure_eight_C_trace_solution_0bb6d19ec10a2a6c.json',
                 'twist52_C_trace_solution_1533e619eb16967f.json'):
    record=json.loads((ROOT/'aj/data'/filename).read_text())
    U=matrix(Z,record['U_polynomial_in_z']);rank=U.nrows()
    m=int(max(c.degree() for c in U.list()))
    Uj=[matrix(K,rank,rank,lambda i,j:U[j,i][h]) for h in range(m+1)]
    H=list(map(K,record['operator_coefficients']))
    system=NewtonTraceSystem(Uj,H,q,t**-2,s)
    initial=[delta**i for i in range(rank)]
    seed=[T(1)] if rank==3 else [T(1),-q**2-q**4]
    found=system.find_certified(initial,seed,max_degree=2)
    assert found is not None and found['checks']['all_index_trace_system_solution']
    expected=(matrix(K,rank,1,record['vector_Newton_coefficients']) if rank==3
              else matrix(K,record['embedding_A']))
    assert found['embedding']==expected
    assert matrix(T,found['embedding'](s=1))*matrix(T,len(seed),1,seed)==matrix(T,rank,1,initial)
    assert found['checks']['boundary_indices_checked']==list(range(m))
    # The generic intertwiner still exists for U,H, but the constrained search
    # must not return it for incompatible ambient data.
    bad=list(initial);bad[1]+=1
    assert system.find_certified(bad,seed,max_degree=2) is None
    try:system.find_certified([T(2)]+initial[1:],seed,max_degree=2)
    except ValueError as error:assert 'first seed' in str(error)
    else:raise AssertionError('inconsistent first coordinate accepted')
print('PASS 4_1 and 5_2 constrained search; exact initial/boundary checks; wrong ambient vectors rejected')
