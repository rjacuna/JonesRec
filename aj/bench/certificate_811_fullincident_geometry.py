"""Structural geometry of actual complete firstaxis quotient; no discarded forcing."""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import load,DiGraph
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--chart',default='boundary13');args=ap.parse_args();st=time.perf_counter()
    d=load(str(OUT/('fullincident_'+args.chart+'_quotient_formal.sobj')));M=d['transports'];dim=M[0].nrows()
    directions=[]
    for name,A in zip(['k2','k3','color'],M):
        edges=[(i,j) for i in range(dim) for j in range(dim) if A[i,j]]
        g=DiGraph([list(range(dim)),edges],format='vertices_and_edges',loops=True)
        directions.append(dict(direction=name,nonzero_entries=len(edges),strong_components=sorted([sorted(c) for c in g.strongly_connected_components()],key=lambda c:c[0]),diagonal_denominator_degrees=[[int(A[i,i].denominator().degree(x)) for x in d['field'].ring().gens()] for i in range(dim)]))
    live={0}
    while True:
        new=live|{j for A in M for i in live for j in range(dim) if A[i,j]}
        if new==live:break
        live=new
    outside=[j for j in range(dim) if j not in live]
    report=dict(chart=d['report']['chart_version'],full_dimension=dim,actual_readout_reachable_indices=sorted(live),unreachable_indices=outside,actual_readout_invariant_dimension=len(live),exact_structural_outside_zeros=all(not A[i,j] for A in M for i in live for j in outside),directions=directions,discarded_actual_source_forcing=False,ann_all_proved=False,seconds=time.perf_counter()-st)
    (OUT/('fullincident_'+args.chart+'_geometry.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='directions'}));print(json.dumps([dict(direction=x['direction'],nonzero_entries=x['nonzero_entries'],strong_component_sizes=[len(c) for c in x['strong_components']]) for x in directions]))
if __name__=='__main__':main()
