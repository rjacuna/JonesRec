"""Select and decompose a regular source projection minor.

Only selection uses a finite-field fiber. All source rows in the saved bank
remain exact QQ(v,N) expressions; inverses and Lean bindings are separate.
"""
import json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,matrix
from certificate_811_target_symbolic_closure_probe import source_bank
from certificate_811_integrated_augmented_source_relations import atomic_save,origin
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    started=time.perf_counter();rows,inputs,labels=source_bank();H=matrix(rows);F=H.base_ring();fp=GF(1000003)
    def sample(f):return fp(f.numerator().change_ring(fp)(4,16))/f.denominator().change_ring(fp)(4,16)
    S=H.apply_map(sample).change_ring(fp);ids=list(S.transpose().pivots());B=H.matrix_from_rows(ids)
    cols=list(S.matrix_from_rows(ids).pivots());minor=B.matrix_from_columns(cols)
    sampleminor=S.matrix_from_rows_and_columns(ids,cols)
    if sampleminor.rank()!=len(ids):raise ArithmeticError('selected source minor is not regular')
    links={('r',i):set() for i in range(len(ids))};links.update({('c',j):set() for j in range(len(cols))})
    for (i,j),f in minor.dict().items():
        if f:links['r',i].add(('c',j));links['c',j].add(('r',i))
    components=[];unseen=set(links)
    while unseen:
        todo=[min(unseen)];found=set()
        while todo:
            node=todo.pop()
            if node in found:continue
            found.add(node);todo.extend(links[node]-found)
        unseen-=found;rr=sorted(i for kind,i in found if kind=='r');cc=sorted(i for kind,i in found if kind=='c')
        if len(rr)!=len(cc):raise ArithmeticError('regular source minor has non-square support component')
        components.append(dict(rows=rr,columns=cc))
    report=dict(status='exact_source_rows_with_regular_projection_minor',source_rows=H.nrows(),selected_rank=len(ids),
        rank_is_lower_bound_only=True,selected_rows=ids,pivot_columns=cols,
        component_sizes=sorted(len(c['rows']) for c in components),coefficient_field='QQ(v,N)',
        source_relations_kernel_bound=False,symbolic_target_closure_proved=False,inputs=inputs,seconds=time.perf_counter()-started)
    stem='actual_raw9_symbolic_source_projection_minor_char0'
    atomic_save(OUT/(stem+'.sobj'),dict(source_rows=H,selected_rows=B,minor=minor,components=components,labels=labels,report=report))
    report['artifact']=origin(OUT/(stem+'.sobj'));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['inputs','selected_rows','pivot_columns']}),flush=True)


if __name__=='__main__':main()
