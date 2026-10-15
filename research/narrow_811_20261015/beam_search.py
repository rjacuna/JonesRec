"""Wider beam and relabelled-start search; no contractions or diagram changes."""
from optimize_order import *
import graph_bracket as G,random
ap=argparse.ArgumentParser();ap.add_argument('source');ap.add_argument('--beam',type=int,default=1000);ap.add_argument('--seeds',type=int,default=4);args=ap.parse_args()
path=Path(args.source).resolve();row=json.loads(gzip.decompress(path.read_bytes()));spec=row['spec'];e=U.edges_of(spec);n=len(spec['order']);bp=replay(spec,spec['order']);best=spec['order'];records=[]
for seed in range(args.seeds):
 t=time.perf_counter();labels=list(range(n))
 if seed:random.Random(seed).shuffle(labels)
 ren={v:labels[v] for v in range(n)};inv={v:k for k,v in ren.items()}
 ee={(ren[v],h):((ren[u],k),w) for (v,h),((u,k),w) in e.items()}
 order=[inv[v] for v in G.crossing_order(ee,beam_width=args.beam)]
 p=replay(spec,order);rec={'seed':seed,'peak_cut':p['peak_cut'],'cut_area':p['cut_area'],'seconds':time.perf_counter()-t};records.append(rec)
 if (p['peak_cut'],p['cut_area'])<(bp['peak_cut'],bp['cut_area']):best=order;bp=p
 print(json.dumps(rec),flush=True)
 result={'source':str(path.relative_to(ROOT)),'beam_width':args.beam,'records':records,'best':bp,'order':best,'skein_contraction_performed':False,'scope':'heuristic fixed-graph order search, not a minimality proof'}
 (HERE/(path.name.removesuffix('.json.gz')+f'_beam_{args.beam}.json')).write_text(json.dumps(result,indent=2)+'\n')
