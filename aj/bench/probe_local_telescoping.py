"""Reproduce finite-field diagnostics for a plat-generated local certificate.

sage -python aj/bench/probe_local_telescoping.py --knot 8_9
No formula for J or C is supplied. Results concern a bounded interior ansatz,
not annihilation, boundaries, minimality, or a complete denominator bound.
"""
import argparse,json,random,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import lcm
from knot_sum import Compiler
from knot_hypergeom import Term
from multitelescoping import from_knot_term

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--knot',choices=['5_2','8_9'],default='8_9')
    ap.add_argument('--points',type=int,default=2)
    args=ap.parse_args()
    word,outer,inner={'5_2':([2,2,-1,-1,2],'e9','z10'),
                      '8_9':([2,2,2,-1,2,-1,-1,2],'e17','z18')}[args.knot]
    start=time.perf_counter()
    term=Term(Compiler().compile(word,4)).unit_lattice()
    problem=from_knot_term(term,outer,[inner])
    out=ROOT/'out/holonomic_source'/f'{args.knot}_local_probes.jsonl'
    out.parent.mkdir(parents=True,exist_ok=True)
    prime=8388593;rng=random.Random(20261001)
    parameters=[{str(v):rng.randrange(2,prime-1) for v in problem.K.ring().gens()}
                for _ in range(args.points)]
    print('prepared',args.knot,'in',time.perf_counter()-start,'seconds',flush=True)
    with out.open('w') as f:
        for order in [1,2,3]:
            rel,rho=problem.relative(order)
            d0=lcm([x.denominator() for x in rel])
            V=problem.R.gen();A=problem.K(problem.K.ring().gen(0))
            back=problem.R(rho[0].numerator()(V/A))
            ds=[('relative',d0),('relative_plus_shifted_numerator',lcm([d0,back]))]
            for label,D in ds:
                for degree in sorted(set([4,12,int(D.degree()),int(D.degree())+8])):
                    for vals in parameters:
                        t=time.perf_counter()
                        result=problem.probe(order,degree,vals,prime,[D])
                        result.update(knot=args.knot,outer=outer,summed=inner,
                                      denominator_strategy=label,denominator_degree=int(D.degree()),
                                      seconds=time.perf_counter()-t)
                        f.write(json.dumps(result)+'\n');f.flush()
                        print(order,label,degree,result['matrix_shape'],
                              'projection',result['telescoper_projection_dimension'],
                              'seconds',round(result['seconds'],3),flush=True)

if __name__=='__main__': main()
