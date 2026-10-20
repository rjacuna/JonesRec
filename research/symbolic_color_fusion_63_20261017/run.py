"""Resumable generic-color fusion for the verified enhanced 6_3 family."""
import sys,json,gzip,time,hashlib,resource,os
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(ROOT/'twobridge')]
import generic as G
from generic import L,label,aa,bb,F,A,Rat,theta,delta
import checkpoints as CP
from descent import descend
from quantum_longitude import K,t,x,Y,SlideReducer
from sage.all import matrix
START=time.monotonic();PEAK=0
sources={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in HERE.glob('*.py')}
raw=(HERE/'design.json').read_bytes();design=json.loads(raw)
pin={'source_sha256':sources,'design_sha256':hashlib.sha256(raw).hexdigest(),'schema':'symbolic-fusion-resume-v1'}
STORE=CP.Store(HERE/'checkpoints',pin);OUT=HERE/'results';OUT.mkdir(exist_ok=True)
def emit(**kw):print(json.dumps(dict(kw,elapsed=time.monotonic()-START,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)),flush=True)
def save_result(name,value):
 p=OUT/name;data=CP.canonical(value)
 if p.exists():assert p.read_bytes()==data,'immutable result conflict'
 else:CP.atomic(p,data)
def pack(colors,states,index,complete=False):return {'colors':[list(c) for c in colors],'states':[[[list(v) for v in s],str(c)] for s,c in sorted(states.items())],'index':index,'complete':complete,'peak_states':PEAK}
def unpack(obj):return tuple(L(*v) for v in obj['colors']),{tuple(L(*v) for v in s):F(c) for s,c in obj['states']}
def boundary(key,colors,states,index,complete=False):
 global PEAK
 PEAK=max(PEAK,len(states))
 # Guard local RAM without killing an uncommitted frontier.
 pressure=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>8*1024**3
 if complete or CP.REQUEST or pressure or time.monotonic()-STORE.last.get(key,0)>120:
  STORE.save(key,pack(colors,states,index,complete));CP.REQUEST=False;emit(phase=key,checkpoint=index,states=len(states),complete=complete)
 if CP.STOP or pressure:emit(status='paused_with_checkpoint',phase=key,index=index);raise SystemExit(75)
def contract(side,events,half,reverse=False):
 global PEAK
 key=side+'-'+half;old=STORE.load(key)
 if old:
  colors,states=unpack(old);index=old['index'];PEAK=max(PEAK,old['peak_states'])
  if old['complete']:return colors,states
 else:colors=(aa,aa);states={(bb+bb,):F(1)};index=0
 for i in range(index,len(events)):
  colors,states=G.step(colors,states,events[i],reverse);boundary(key,colors,states,i+1)
  if i%5==0:emit(side=side,phase=half,event=i+1,total=len(events),states=len(states))
 boundary(key,colors,states,len(events),True);return colors,states

def fuse(side,colors,states,p,n,half):
 global PEAK
 key=side+'-'+half+'-fused';old=STORE.load(key)
 if old and old['complete']:
  _,out=unpack(old);PEAK=max(PEAK,old['peak_states']);return out
 groups={}
 for s,v in states.items():groups.setdefault((s[:p-1],s[p+n-2:]),{})[s[p-1:p+n-2]]=v
 entries=sorted(groups.items());out={};start=0
 if old:_,out=unpack(old);start=old['index']
 for index in range(start,len(entries)):
  (prefix,suffix),group=entries[index];u=prefix[-1] if prefix else colors[0];total=suffix[0];block=colors[p:p+n]
  for stage in range(n-1):
   new={}
   for local,v in group.items():
    prev=block[0] if stage==0 else local[stage-1];following=block[stage+1];terminal=total if stage==n-2 else local[stage+1]
    for e in G.intersect(prev,following,u,terminal):
     c=G.recouple(u,prev,local[stage],following,terminal,e)
     if c:
      target=local[:stage]+(e,)+local[stage+1:];new[target]=new.get(target,F(0))+v*c
   group={s:v for s,v in new.items() if v};PEAK=max(PEAK,len(group))
  for local,v in group.items():out[prefix+local+suffix]=v
  boundary(key,colors,out,index+1)
 boundary(key,colors,out,len(entries),True);return out

def fused_norm(colors,state,p,n):
 r=Rat();previous=colors[0]
 for color,total in zip(colors[1:p],state[:p-1]):r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 block=colors[p:p+n];local=state[p-1:p+n-2];a=block[0]
 for b,total in zip(block[1:],local):r.mul(theta(a,b,total)).mul(delta(total),-1);a=total
 terminal=state[p+n-2];r.mul(theta(previous,a,terminal)).mul(delta(terminal),-1);previous=terminal
 for color,total in zip(colors[p+n:],state[p+n-1:]):r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 r.mul(theta(aa,aa,bb+bb),-1).mul(delta(bb+bb));return r.value()
def compute(side,d):
 existing=OUT/(side+'_columns.json')
 if existing.exists():return [{tuple(m[:4]):m[4] for m in rows} for rows in json.loads(existing.read_text())]
 events=d['diagram']['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop');p,n=events[cut][1:]
 colors,left=contract(side,events[:cut],'left');rc,right=contract(side,list(reversed(events[cut+1:])),'right',True);assert colors==rc
 left=fuse(side,colors,left,p,n,'left');right=fuse(side,colors,right,p,n,'right')
 key=side+'-weights';old=STORE.load(key);weights={};start=0
 if old:weights={L(*d):F(c) for d,c in old['weights']};start=old['index']
 items=sorted(left.items())
 if not(old and old['complete']):
  for i in range(start,len(items)):
   state,value=items[i]
   if state in right:
    channel=state[p+n-3];weights[channel]=weights.get(channel,F(0))+value*right[state]*fused_norm(colors,state,p,n)
   if CP.REQUEST or time.monotonic()-STORE.last.get(key,0)>120 or i+1==len(items):
    STORE.save(key,{'weights':[[list(d),str(c)] for d,c in sorted(weights.items())],'index':i+1,'complete':i+1==len(items)});CP.REQUEST=False;emit(side=side,phase='weights',checkpoint=i+1,total=len(items))
   if CP.STOP:raise SystemExit(75)
 weights={channel:c*(-A**3)**d['framing'] for channel,c in weights.items() if c}
 save_result(side+'_weights.json',[[list(ch),str(c)] for ch,c in sorted(weights.items())]);emit(side=side,phase='weights_complete',channels=len(weights))
 columns=[]
 for j in range(d['maximum_power']+1):
  path=OUT/(side+f'_moment_{j}.json')
  if path.exists():raw={tuple(row[:4]):row[4] for row in json.loads(path.read_text())}
  else:
   moment=sum(c*(-G.power(ch+ch+2)-1/G.power(ch+ch+2))**j for ch,c in weights.items())
   raw=descend(moment);save_result(side+f'_moment_{j}.json',[[*m,c] for m,c in sorted(raw.items())])
  columns.append(raw);emit(side=side,phase='moment_complete',power=j,terms=len(raw))
  if CP.STOP:raise SystemExit(75)
 save_result(side+'_columns.json',[[[*m,c] for m,c in sorted(raw.items())] for raw in columns]);return columns

def main():
 values={}
 for side in ('U','V','left','right'):values[side]=compute(side,design['designs'][side])
 def yp(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
 rank=design['rank'];slides={rank+j:yp(values['right'][j])-yp(values['left'][j]) for j in range(2*rank-2)}
 reducer=SlideReducer(rank,slides)
 for slope,side in enumerate(('U','V')):
  result=reducer.columns([yp(p) for p in values[side][:rank]])*(-K(t)**3)**(-design['designs'][side]['surface_writhe']-slope)
  save_result(side+'_matrix.json',[[str(c) for c in row] for row in result.rows()]);emit(side=side,phase='matrix_saved')
 save_result('result.json',{'complete':True,'current_attempt_seconds':time.monotonic()-START,'peak_fusion_states':PEAK,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'resumed_phases':STORE.resumed,'generic_matrices_constructed':True,'independent_full_matrix_reference_available':False,'annihilation_test_started':False,'AWS_used':False,'color_evaluations':0,'interpolation':False,'source_pin':pin})
 emit(status='complete')
if __name__=='__main__':main()
