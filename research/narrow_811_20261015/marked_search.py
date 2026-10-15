"""Marked R1/R2/R3 width search with complete winding/framing receipts."""
from optimize_order import *
from width_search import normalize,encode
import graph_bracket as G
ap=argparse.ArgumentParser();ap.add_argument('source');ap.add_argument('--seeds',type=int,default=16);ap.add_argument('--iterations',type=int,default=500);args=ap.parse_args()
path=Path(args.source).resolve();row=json.loads(gzip.decompress(path.read_bytes()));spec=row['spec'];initial=U.edges_of(spec)
best=dict(spec);bp=replay(best,best['order']);records=[]
for seed in range(args.seeds):
 t=time.perf_counter();e,extra=G.level_simplify(initial,iterations=args.iterations,seed=seed);e=normalize(e)
 candidate=dict(spec,edges=encode(e),factor=U.encode((U.G.Poly(U.decode(spec['factor']))*extra).d))
 candidate['order']=G.crossing_order(e,beam_width=100)
 order,pp,log=optimize(candidate,runs=3,sweeps=20)
 candidate['order']=order;candidate['contracted_crossings']=len(order)
 p=replay(candidate,order)
 rec={'seed':seed,'peak_cut':p['peak_cut'],'cut_area':p['cut_area'],'crossings':len(order),'seconds':time.perf_counter()-t}
 records.append(rec);print(json.dumps(rec),flush=True)
 if (p['peak_cut'],p['cut_area'],len(order))<(bp['peak_cut'],bp['cut_area'],len(best['order'])):best=candidate;bp=p
 result={'source':str(path.relative_to(ROOT)),'best':{'spec':best,**bp},'records':records,'iterations_per_seed':args.iterations,'skein_contraction_performed':False,'scope':'finite seeded marked Reidemeister search and heuristic orders, no minimality claim'}
 (HERE/(path.name.removesuffix('.json.gz')+'_marked_search.json.gz')).write_bytes(gzip.compress(json.dumps(result).encode(),mtime=0))
