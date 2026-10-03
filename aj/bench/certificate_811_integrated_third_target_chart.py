"""Actual augmented174 target row and its bounded third-variable chart.

Combine the old quotient/lower/terminal target with the genuine born2 bridge
on the same k3 box. Keep born3's different k2 box separate. Literal support
and pole profiles help choose a bounded final reduction; they do not prove
characteristic-zero source relations or annihilation.
"""
import hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,save,vector,matrix
from certificate_811_local import OUT


def strongly_connected(graph):
    index={};low={};stack=[];onstack=set();components=[]
    def visit(v):
        index[v]=low[v]=len(index);stack.append(v);onstack.add(v)
        for w in graph[v]:
            if w not in index:visit(w);low[v]=min(low[v],low[w])
            elif w in onstack:low[v]=min(low[v],index[w])
        if low[v]==index[v]:
            part=[]
            while True:
                w=stack.pop();onstack.remove(w);part.append(w)
                if w==v:break
            components.append(sorted(part))
    for v in graph:
        if v not in index:visit(v)
    return components


def main():
    start=time.perf_counter()
    input_paths=[OUT/'actual_integrated_third_coupled_n2.sobj',
                 OUT/'actual_integrated_born2_symbolic_target_n2.sobj',
                 OUT/'actual_integrated_third_target_ledger_n2.sobj']
    coupled,born,ledger=[load(str(p)) for p in input_paths]
    K=coupled['field'];P=K.ring();F=P.base_ring();v=F(4);n=2;Z=P.gen()
    M=coupled['coupled_third_transport174']
    original=vector(K,list(coupled['target_quotient130'])+
                    list(coupled['target_negative_lower32'])+
                    list(coupled['target_positive_terminal12']))
    augmented=vector(K,list(original))
    augmented[162:]=augmented[162:]+vector(K,list(born['actual_terminal12_target']))
    def evaluate(f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('augmented third target original rational guard fails')
        return F(f.numerator()(z))/den
    comparisons=0;values=[]
    for row in ledger['k3_box_rows']:
        z=v**(2*row['k3']);actual=vector(F,[evaluate(f,z) for f in augmented])
        if actual!=row['target174']:raise ArithmeticError('symbolic augmented174 row differs from actual lattice ledger')
        value=actual.dot_product(row['actual_source174'])
        if value!=F(row['assembled_target']):raise ArithmeticError('symbolic augmented174 actual source contraction fails')
        comparisons+=len(actual);values.append(dict(k3=row['k3'],actual_augmented_target=int(value)))
    initial={i for i,f in enumerate(augmented) if f};active=set(initial);pending=list(initial)
    while pending:
        i=pending.pop()
        for j,f in enumerate(M.row(i)):
            if f and j not in active:active.add(j);pending.append(j)
    active=sorted(active);omitted=sorted(set(range(174))-set(active))
    if any(M[i,j] for i in active for j in omitted):raise ArithmeticError('literal target support closure failed')
    graph={i:[j for j in active if M[i,j]] for i in active}
    components=strongly_connected(graph)
    where={i:j for j,c in enumerate(components) for i in c}
    component_edges=sorted({(where[i],where[j]) for i,js in graph.items() for j in js if where[i]!=where[j]})
    denominators=[];denominator_lookup={}
    def denominator_index(p):
        p=p.monic();key=tuple(map(int,p.list()))
        if key not in denominator_lookup:
            fac=p.factor();out=[];reconstructed=P(fac.unit())
            for a,m in fac:
                reconstructed*=a**m
                root=-a[0]/a[1] if a.degree()==1 else None
                # At this actual n2 fiber, N=v² merges several generic pole
                # orbits. The exponent is a fiber diagnostic only.
                exponents=[e for e in range(-64,65) if root is not None and v**(2*e)==root]
                out.append(dict(polynomial=list(map(int,a.list())),degree=int(a.degree()),
                                multiplicity=int(m),root=None if root is None else int(root),
                                fiber_geometric_exponents=exponents))
            if reconstructed!=p:raise ArithmeticError('augmented target denominator factor reconstruction fails')
            denominator_lookup[key]=len(denominators)
            denominators.append(dict(coefficients=list(key),degree=int(p.degree()),factors=out))
        return denominator_lookup[key]
    target_profiles=[dict(coordinate=i,numerator_degree=int(f.numerator().degree()),
                          denominator_index=denominator_index(f.denominator())) for i,f in enumerate(augmented) if f]
    matrix_profile=[]
    for i in active:
        for j in graph[i]:
            f=M[i,j]
            matrix_profile.append(dict(row=i,column=j,numerator_degree=int(f.numerator().degree()),
                                       denominator_index=denominator_index(f.denominator())))
    report=dict(status='actual_augmented174_symbolic_target_chart_replayed',
                input_artifacts=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in input_paths],
                n=n,v=int(v),N=int(v**n),prime=int(F.characteristic()),formal_variable=str(Z),
                source_dimension=174,initial_target_support=sorted(initial),
                closed_target_support=active,literal_outgoing_zero_coordinates=omitted,
                strongly_connected_component_sizes=sorted([len(c) for c in components],reverse=True),
                strongly_connected_components=components,component_edges=component_edges,
                target_profiles=target_profiles,matrix_nonzero_entries=len(matrix_profile),
                matrix_profiles=matrix_profile,denominator_polynomials=denominators,
                independent_actual_lattice_coefficient_comparisons=comparisons,
                actual_augmented_target_by_k3=values,
                actual_augmented_k3_box_total=int(sum((F(r['actual_augmented_target']) for r in values),F(0))),
                different_born3_box_and_born23_endpoint_still_required=True,
                actual_domain='source174 on 0<=k3<=n; born3 source11 separately on0<=k2<=n',
                characteristic_zero=False,generic_pole_orbits_not_inferred_from_actual_fiber=True,
                final_third_flux_found=False,kernel_source_binding_complete=False,ann_all_proved=False,
                seconds=time.perf_counter()-start)
    save(dict(field=K,augmented_target174=augmented,active_coordinates=active,
              active_target=vector(K,[augmented[i] for i in active]),
              active_transport=M.matrix_from_rows_and_columns(active,active),report=report),
         str(OUT/'actual_integrated_third_augmented_target_chart_n2.sobj'))
    path=OUT/'actual_integrated_third_augmented_target_chart_n2.json'
    path.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(path=str(path),bytes=path.stat().st_size,
                          sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          support=len(initial),closed_support=len(active),
                          component_sizes=report['strongly_connected_component_sizes'],
                          denominators=len(denominators),coefficient_comparisons=comparisons,
                          actual_k3_box_total=report['actual_augmented_k3_box_total'],
                          seconds=report['seconds'])),flush=True)


if __name__=='__main__':main()
