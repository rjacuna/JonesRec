"""Small, isolated memory experiment. No large-knot benchmark entry point.

python3 twobridge/benchmark_disk_frontier.py --storage disk --terms 200000
sage -python twobridge/benchmark_disk_frontier.py --storage disk --figure-eight
"""
import argparse
import json
from pathlib import Path
import resource
import sys
import tempfile
import time
from computation_resources import resources
from disk_frontier import DiskFrontier
from skein_store import Store,digest


def run(storage, terms, figure_eight):
    with tempfile.TemporaryDirectory() as directory:
        with resources(frontier_storage=storage,frontier_chunk_terms=512,frontier_cache_mib=1,
                       memory_limit_gib=2):
            if figure_eight:
                from le_geometry import peripheral,as_curve
                from k811_longitude_first_jet import basis
                from u_laurent_engine import compile_diagram,encode
                from longitude_laurent_engine import evaluate
                spec,_=compile_diagram([as_curve(peripheral(5,3,0)[0])]+basis(1),r3=200,beam=50)
                store=Store(Path(directory)/'facts.sqlite')
                started=time.monotonic()
                answer,stats=evaluate(spec,store,'benchmark',checkpoint_every=5)
                result={'kind':'4_1 U with one core','output_sha256':digest(encode(answer)),**stats}
            else:
                started=time.monotonic()
                if storage=='memory':
                    source={(i,0,0,0):10**50+i for i in range(terms)}
                    target={}
                    for (i,a,b,d),c in source.items():
                        for j in (i,i+1):
                            m=(j,a,b,d);target[m]=target.get(m,0)+c
                    count=len(target);total=sum(target.values())
                else:
                    with DiskFrontier(Path(directory)/'work.sqlite',{'terms':terms},512,1) as disk:
                        disk.initialize(fragments=(((),[[i,0,0,0,10**50+i]]) for i in range(terms)))
                        while True:
                            rows=disk.batch()
                            if not rows:break
                            disk.add_batch(rows,((r[0],(j,0,0,0),int(r[5]))
                                for r in rows for j in (r[1],r[1]+1)))
                        _,count=disk.finish_layer()
                        total=sum(row[4] for _,fragment in disk.fragments(512) for row in fragment)
                assert count==terms+1
                assert total==2*terms*10**50+terms*(terms-1)
                result={'kind':'synthetic single polynomial','input_terms':terms,'output_terms':count,
                        'coefficient_sum':str(total)}
            result['seconds']=time.monotonic()-started
            peak=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
            result.update(storage=storage,peak_rss_bytes=peak if sys.platform=='darwin' else peak*1024,
                          chunk_terms=512,cache_mib=1)
            return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--storage',choices=('memory','disk'),required=True)
    ap.add_argument('--terms',type=int,default=50000)
    ap.add_argument('--figure-eight',action='store_true')
    args=ap.parse_args()
    if not 1<=args.terms<=200000:ap.error('this local synthetic experiment is limited to 200000 terms')
    print(json.dumps(run(args.storage,args.terms,args.figure_eight),sort_keys=True))
