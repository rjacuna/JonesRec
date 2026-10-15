"""Optimize orders without changing a marked graph; replay cuts independently."""
from pilot import *
import subprocess,argparse

def replay(spec,order):
 edges=U.edges_of(spec);assert sorted(order)==list(range(len(edges)//4))
 boundary=set();cuts=[]
 for v in order:
  for h in range(4):
   other,w=edges[v,h];assert edges[other]==((v,h),tuple(-a for a in w))
   if other[0]==v:continue
   edge=tuple(sorted(((v,h),other)))
   if edge in boundary:boundary.remove(edge)
   else:boundary.add(edge)
  cuts.append(len(boundary))
 assert not boundary
 return {'peak_cut':max(cuts,default=0),'cut_area':sum(cuts),'cuts':cuts}

def optimize(spec,runs=12,sweeps=40):
 pairs=[(v,u) for v,h,u,k,a,b in spec['edges'] if (v,h)<(u,k)]
 text=f"{len(spec['order'])} {len(pairs)}\n"+'\n'.join(f'{v} {u}' for v,u in pairs)+'\n'+' '.join(map(str,spec['order']))+'\n'
 ans=subprocess.run(['/tmp/jonesrec-811-order-search',str(runs),str(sweeps)],input=text,text=True,capture_output=True,check=True)
 vals=list(map(int,ans.stdout.split()));order=vals[1:];p=replay(spec,order)
 assert p['peak_cut']==vals[0]
 return order,p,ans.stderr

if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('source');ap.add_argument('--runs',type=int,default=12);ap.add_argument('--sweeps',type=int,default=40);args=ap.parse_args()
 path=Path(args.source).resolve();row=json.loads(gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_text())
 order,p,log=optimize(row['spec'],args.runs,args.sweeps)
 result={'source':str(path.relative_to(ROOT)),'initial':replay(row['spec'],row['spec']['order']),'optimized':p,'order':order,'runs':args.runs,'sweeps':args.sweeps,'log':log,'scope':'fixed graph heuristic; exact cut replay, no global minimality claim','skein_contraction_performed':False}
 target=HERE/(path.name.removesuffix('.json.gz')+'_order.json');assert not target.exists();target.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps({k:v for k,v in result.items() if k not in ('initial','optimized','order','log')}),p['peak_cut'],p['cut_area'],flush=True)
