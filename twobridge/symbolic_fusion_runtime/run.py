"""Resumable symbolic fusion. Explicit CLI; importing never starts work."""
import sys,json,time,os,argparse,hashlib
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(ROOT/'twobridge')]
import generic as G
import tuple_indices as TI
from generic import L,label,aa,bb,F,A,Rat,theta,delta
import checkpoints as CP
from descent import descend
from gamma_insertions import moments as gamma_moments
from resources import source_pin,memory_snapshot,pressure
from kernels import EventPool
from quantum_longitude import K,t,x,Y,SlideReducer
from sage.all import matrix
PEAK=0
REUSE_PLAN={}
BACKEND='central'
RESIDENT=None
NESTED_SPEC=None
INSERTION_METHOD='ordinary'

def emit(**kw):
    print(json.dumps(dict(kw,elapsed=time.monotonic()-START,**memory_snapshot())),flush=True)
def save_result(name,value):RESULTS.save(name,value)
def pack(colors,states,index,complete=False):
    return {'colors':[list(c) for c in colors],'states':states,'index':index,'complete':complete,'peak_states':PEAK}
def unpack(obj):return tuple(L(*v) for v in obj['colors']),obj['states']
def boundary(key,colors,states,index,complete=False):
    global PEAK
    PEAK=max(PEAK,len(states));p=pressure(memory_snapshot(),RESERVE,CEILING)
    # Avoid rewriting the same completed state merely to mark it complete.
    due=complete or CP.REQUEST or CP.STOP or p or time.monotonic()-STORE.last.get(key,time.monotonic())>INTERVAL
    if due:
        STORE.save(key,pack(colors,states,index,complete));CP.REQUEST=False
        emit(phase=key,checkpoint=index,states=len(states),complete=complete)
    if CP.STOP or p:emit(status='paused_with_checkpoint',phase=key,index=index);raise SystemExit(75)

def validate_polynomial(rows):
    seen=set()
    for row in rows:
        if len(row)!=5 or any(type(v)!=int for v in row):raise ValueError('polynomial schema')
        key=tuple(row[:4])
        if key in seen:raise ValueError('duplicate monomial')
        seen.add(key)
def validate_columns(rows):
    if not isinstance(rows,list):raise ValueError('columns must be a list')
    for row in rows:validate_polynomial(row)
def decode_columns(rows):return [{tuple(m[:4]):m[4] for m in row} for row in rows]
def contract(side,events,half,reverse=False):
 global PEAK
 key=side+'-'+half;STORE.last.setdefault(key,time.monotonic())
 for source,captures in REUSE_PLAN.items():
  for witnesses in captures.values():
   for witness in witnesses:
    if witness['target']==key and STORE.seed_prefix(source,key,witness):
     emit(phase=key,checkpoint=witness['events'],reused_from=source)
 restore_started=time.monotonic()
 if STORE._head(key).exists():emit(phase=key,status='restoring_checkpoint')
 old=STORE.load(key)
 if old:
  emit(phase=key,status='checkpoint_restored',checkpoint=old['index'],states=len(old['states']),complete=old['complete'],restore_seconds=time.monotonic()-restore_started)
  colors,states=unpack(old);index=old['index'];PEAK=max(PEAK,old['peak_states'])
  if not 0<=index<=len(events) or (old['complete'] and index!=len(events)):raise ValueError('invalid contraction checkpoint index')
  if old['complete']:return colors,states
 else:colors=(aa,aa);states={(bb+bb,):F(1)};index=0
 for i in range(index,len(events)):
  try:updated_colors,updated_states=POOL.step(colors,states,events[i],reverse)
  except BaseException:
   # Partial parallel chunks are not a complete event. Preserve its input.
   STORE.save(key,pack(colors,states,i,False))
   raise
  colors,states=updated_colors,updated_states
  for witness in REUSE_PLAN.get(key,{}).get(i+1,[]):
   target=witness['target']
   if not STORE._head(target).exists():
    obj=pack(colors,states,i+1,witness.get('complete',True));obj['prefix_witness']=witness
    STORE.save(target,obj);emit(phase=target,checkpoint=i+1,reused_from=key)
  boundary(key,colors,states,i+1,i+1==len(events))
  if i%5==0:emit(side=side,phase=half,event=i+1,total=len(events),states=len(states))
 if index==len(events) and not (old and old['complete']):boundary(key,colors,states,len(events),True)
 return colors,states

def fuse(side,colors,states,p,n,half):
 global PEAK
 layout=TI.BlockLayout(colors,p,n)
 key=side+'-'+half+'-fused';STORE.last.setdefault(key,time.monotonic());old=STORE.load(key)
 if old and old['complete']:
  _,out=unpack(old);PEAK=max(PEAK,old['peak_states']);return out
 groups={}
 for s,v in states.items():
  prefix,local,suffix=layout.split(s)
  groups.setdefault((prefix,suffix),{})[local]=v
 entries=sorted(groups.items());out={};start=0
 if old:_,out=unpack(old);start=old['index']
 emit(phase=key,status='fusion_started',completed_groups=start,total_groups=len(entries))
 committed=start
 try:
  if POOL.workers>1 and len(states)>=POOL.threshold:
   for index,group,peak in POOL.fuse_groups(colors,entries,p,n,start):
    PEAK=max(PEAK,peak);out.update(group)
    committed=index+1
    boundary(key,colors,out,index+1,index+1==len(entries))
  else:
   for index in range(start,len(entries)):
    (prefix,suffix),group=entries[index]
    for stage in range(n-1):
     new={}
     for local,v in group.items():
      u,prev,old,following,terminal=layout.parameters(prefix,local,suffix,stage)
      for e in G.intersect(prev,following,u,terminal):
       c=G.recouple(u,prev,old,following,terminal,e)
       if c:
        target=TI.replace(local,stage,e);new[target]=new.get(target,F(0))+v*c
     group={s:v for s,v in new.items() if v};PEAK=max(PEAK,len(group))
    for local,v in group.items():out[layout.join(prefix,local,suffix)]=v
    committed=index+1
    boundary(key,colors,out,index+1,index+1==len(entries))
 except BaseException:
  saved_path=STORE._head(key)
  already_saved=False
  if saved_path.exists():
   head=json.loads(saved_path.read_text());STORE._verify_manifest(head)
   already_saved=head['meta'].get('index')==committed and head['meta'].get('complete')==(committed==len(entries))
  if not already_saved:STORE.save(key,pack(colors,out,committed,committed==len(entries)))
  raise
 if start==len(entries):boundary(key,colors,out,len(entries),True)
 return out

def block_channel(colors,state,p,n):
 return TI.BlockLayout(colors,p,n).channel(state)

def fused_norm(colors,state,p,n):
 previous,prefix,a,block,terminal,suffix=TI.BlockLayout(colors,p,n).norm_parts(state)
 r=Rat()
 for color,total in prefix:r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 for b,total in block:r.mul(theta(a,b,total)).mul(delta(total),-1);a=total
 r.mul(theta(previous,a,terminal)).mul(delta(terminal),-1);previous=terminal
 for color,total in suffix:r.mul(theta(previous,color,total)).mul(delta(total),-1);previous=total
 r.mul(theta(aa,aa,bb+bb),-1).mul(delta(bb+bb));return r.value()
def completed_fused_half(side,half):
 key=side+'-'+half+'-fused';path=STORE._head(key)
 if not path.exists():return None
 head=json.loads(path.read_text());STORE._verify_manifest(head)
 if not head['meta'].get('complete'):return None
 restored=STORE.load(key)
 emit(phase=key,status='completed_fused_half_reused',states=len(restored['states']))
 return unpack(restored)

def compute_central(side,d):
 global PEAK
 existing=OUT/(side+'_columns.json')
 if existing.with_name(existing.name+'.receipt.json').exists():
  rows=RESULTS.load(side+'_columns.json',validate=validate_columns)
  if len(rows)!=d['maximum_power']+1:raise ValueError('column count mismatch')
  return decode_columns(rows)
 cached_weights=STORE.load(side+'-weights')
 if cached_weights and cached_weights['complete']:
  weights=dict(cached_weights['weights'])
 else:
  events=d['diagram']['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop');p,n=events[cut][1:]
  if HALF_WORKERS>1 and memory_snapshot()['available_bytes']>4*RESERVE:
   import multiprocessing
   from concurrent.futures import ProcessPoolExecutor
   from half_worker import evaluate
   jobs=[]
   for half,seq,reverse in (('left',events[:cut],False),('right',list(reversed(events[cut+1:])),True)):
    path=RUN_ROOT/'halves'/(side+'-'+half)
    jobs.append((side,half,seq,reverse,str(path),STORE.pin,INTERVAL,RESERVE,CEILING))
   if POOL.pool is None:POOL.pool=ProcessPoolExecutor(POOL.workers,mp_context=multiprocessing.get_context('spawn'))
   futures=[POOL.pool.submit(evaluate,job) for job in jobs]
   paths=[POOL.wait_future(f) for f in futures]
   restored=[]
   for half,path in zip(('left','right'),paths):
    shard=CP.Store(path,STORE.pin)
    try:obj=shard.load(side+'-'+half)
    finally:shard.close()
    if not obj['complete']:raise ValueError('half task incomplete')
    PEAK=max(PEAK,obj['peak_states']);restored.append(unpack(obj))
   (colors,left),(rc,right)=restored
  else:
   ready=completed_fused_half(side,'left') if HALF_FIRST else None
   if ready is None:colors,left=contract(side,events[:cut],'left')
   else:colors,left=ready
  if HALF_FIRST and (HALF_WORKERS>1 or ready is None):left=fuse(side,colors,left,p,n,'left')
  if not (HALF_WORKERS>1 and 'restored' in locals()):rc,right=contract(side,list(reversed(events[cut+1:])),'right',True)
  if colors!=rc:raise ValueError('boundary colors differ')
  if not HALF_FIRST:left=fuse(side,colors,left,p,n,'left')
  right=fuse(side,colors,right,p,n,'right')
  key=side+'-weights';STORE.last.setdefault(key,time.monotonic());old=STORE.load(key);weights={};start=0
  if old:weights=dict(old['weights']);start=old['index']
  items=sorted(left.items())
  if not(old and old['complete']):
   if side=='V' and POOL.workers>1:
    from weight_batches import accumulate
    saved_index=start if old else -1
    def checkpoint(index,partial,force=False):
     nonlocal saved_index
     if index!=saved_index and (force or CP.REQUEST or time.monotonic()-STORE.last[key]>INTERVAL or index==len(items)):
      STORE.save(key,{'weights':partial,'index':index,'complete':index==len(items)})
      saved_index=index;CP.REQUEST=False;emit(side=side,phase='weights',checkpoint=index,total=len(items))
    weights=accumulate(POOL,items,right,colors,p,n,start,weights,checkpoint,emit)
   else:
    for i in range(start,len(items)):
     state,value=items[i]
     if state in right:
      channel=block_channel(colors,state,p,n);weights[channel]=weights.get(channel,F(0))+value*right[state]*fused_norm(colors,state,p,n)
     if CP.REQUEST or time.monotonic()-STORE.last[key]>INTERVAL or i+1==len(items):
      STORE.save(key,{'weights':weights,'index':i+1,'complete':i+1==len(items)});CP.REQUEST=False;emit(side=side,phase='weights',checkpoint=i+1,total=len(items))
     if CP.STOP:raise SystemExit(75)
 weights={channel:c*(-A**3)**d['framing'] for channel,c in weights.items() if c}
 if not (cached_weights and cached_weights['complete']):del left,right,items
 emit(side=side,phase='cache_metrics',caches=G.cache_stats())
 save_result(side+'_weights.json',[[list(ch),str(c)] for ch,c in sorted(weights.items())]);emit(side=side,phase='weights_complete',channels=len(weights))
 pending=[j for j in range(d['maximum_power']+1)
          if not (OUT/(side+f'_moment_{j}.json.receipt.json')).exists()]
 insertions=iter(gamma_moments(weights,pending))
 columns=[]
 for j in range(d['maximum_power']+1):
  path=OUT/(side+f'_moment_{j}.json')
  if path.with_name(path.name+'.receipt.json').exists():raw={tuple(row[:4]):row[4] for row in RESULTS.load(side+f'_moment_{j}.json',validate=validate_polynomial)}
  else:
   power,moment=next(insertions)
   if power!=j:raise RuntimeError('gamma insertion order mismatch')
   raw=descend(moment)
   if d.get('mirror_A'):raw={(-a,b,bp,dg):c for (a,b,bp,dg),c in raw.items()}
   save_result(side+f'_moment_{j}.json',[[*m,c] for m,c in sorted(raw.items())])
  columns.append(raw);emit(side=side,phase='moment_complete',power=j,terms=len(raw))
  if CP.STOP:raise SystemExit(75)
 save_result(side+'_columns.json',[[[*m,c] for m,c in sorted(raw.items())] for raw in columns]);return columns

def compute(side,d):
    """Worker-owned contractions feed the unchanged exact descent/reduction."""
    global RESIDENT,PEAK
    columns=OUT/(side+'_columns.json.receipt.json')
    weights=STORE._head(side+'-weights')
    if NESTED_SPEC is not None and side in ('U','V') and not columns.exists() and not weights.exists():
        if BACKEND=='resident':
            from resident import Resident
            if RESIDENT is None:
                RESIDENT=Resident(RUN_ROOT/'resident',STORE.pin,POOL.workers,
                                  reserve=RESERVE,interval=INTERVAL)
                for rank in range(POOL.workers):
                    freeze_sources(STORE.pin,RESIDENT.root/'actors'/str(rank)/'source')
            families=(RESIDENT.evaluate_nested(NESTED_SPEC) if INSERTION_METHOD=='joint'
                      else RESIDENT.evaluate_separate_insertions(NESTED_SPEC))
            PEAK=max(PEAK,RESIDENT.peak_states)
            RESIDENT.all(op='drop',prefix='joint-')
            RESIDENT.all(op='drop',prefix='algebraic-')
        else:
            from nested_insertions import weights as nested_weights
            p,n=NESTED_SPEC['p'],NESTED_SPEC['n']
            colors,left=contract('joint',NESTED_SPEC['prefix'],'left')
            if INSERTION_METHOD=='separate':
                from meridian import full_twist
                _,twisted=full_twist(colors,left,NESTED_SPEC['position'],NESTED_SPEC['sign'])
                twisted=fuse('algebraic-V',colors,twisted,p,n,'left')
            left=fuse('joint',colors,left,p,n,'left')
            rc,right=contract('joint',list(reversed(NESTED_SPEC['right'])),'right',True)
            if colors!=rc:raise ValueError('Left and right frontier colors differ.')
            right=fuse('joint',rc,right,p,n,'right')
            if INSERTION_METHOD=='joint':
                families=nested_weights(colors,left,right,p,n,NESTED_SPEC['sign'],fused_norm)
            else:
                families={}
                for member,frontier in (('U',left),('V',twisted)):
                    row={}
                    for state,value in frontier.items():
                        if state in right:
                            ch=block_channel(colors,state,p,n)
                            row[ch]=row.get(ch,F(0))+value*right[state]*fused_norm(colors,state,p,n)
                    families[member]={ch:c for ch,c in row.items() if c}
                del twisted
            del left,right
        for member,values in families.items():
            STORE.save(member+'-weights',{'weights':values,'index':1,'complete':True})
        emit(phase=INSERTION_METHOD+'_insertions',common_left_evaluations=1,common_right_evaluations=1,
             separate_V_left_evaluations=0,meridian_method='diagonal' if INSERTION_METHOD=='joint' else 'recoupling')
    elif BACKEND=='resident' and not columns.exists() and not weights.exists():
        from resident import Resident
        if RESIDENT is None:
            RESIDENT=Resident(RUN_ROOT/'resident',STORE.pin,POOL.workers,
                              reserve=RESERVE,interval=INTERVAL)
            for rank in range(POOL.workers):
                freeze_sources(STORE.pin,RESIDENT.root/'actors'/str(rank)/'source')
        values=RESIDENT.evaluate(side,d,REUSE_PLAN)
        STORE.save(side+'-weights',{'weights':values,'index':1,'complete':True})
        PEAK=max(PEAK,RESIDENT.peak_states)
        RESIDENT.all(op='drop',prefix=side+'-')
        emit(side=side,phase='resident_weights_saved',channels=len(values))
    return compute_central(side,d)


def freeze_sources(pin,directory):
    directory.mkdir(parents=True,exist_ok=True)
    for name,sha in pin['sources'].items():
        data=Path(name).read_bytes()
        if hashlib.sha256(data).hexdigest()!=sha:raise ValueError('source changed during snapshot')
        path=directory/(sha+'-'+Path(name).name)
        if not path.exists():CP.atomic(path,data)
    target=directory/'manifest.json'
    if target.exists() and json.loads(target.read_text())!=pin:raise ValueError('source archive conflict')
    if not target.exists():CP.atomic(target,CP.canonical(pin))

def compute_slide_families(design):
    """Evaluate each base closure once, then insert every gamma power.

    compute retains the fused channel weights independently of the moment
    outputs, so a restart or a missing moment never needs another contraction.
    Catalogs containing only saved slides remain supported.
    """
    started=time.monotonic();count=2*design['rank']-2
    if 'saved_slides' in design:
        slides={}
        for side in ('left','right'):
            rows=design['saved_slides'][side];validate_columns(rows)
            if len(rows)<count:raise ValueError('not enough saved slide powers')
            slides[side]=decode_columns(rows)
        method='saved-polynomials'
    else:
        for side in ('left','right'):
            if design['designs'][side]['maximum_power']<count-1:
                raise ValueError('not enough base-closure gamma powers')
        slides={side:compute(side,design['designs'][side]) for side in ('left','right')}
        method='base-closure-channel-weights'
    info={'method':method,'base_closures':['left','right'],
          'powers_per_closure':count,'seconds':time.monotonic()-started}
    emit(phase='slides_complete',**info)
    return slides,info

def execute(design_path,out,workers=1,mode='ordinary',threshold=4096,interval=480,reserve=2*2**30,ceiling=None,half_first=False,legacy=None,partition='destination',half_workers=1,task_cache=True,transport='structural',parallel_stage='all',reuse_prefixes=None,through='V',backend='resident',algebraic_insertions=False):
    global START,STORE,OUT,RESULTS,POOL,RESERVE,CEILING,INTERVAL,HALF_FIRST,design,PEAK,HALF_WORKERS,RUN_ROOT,REUSE_PLAN,BACKEND,RESIDENT,NESTED_SPEC,INSERTION_METHOD
    if backend not in ('resident','central'):raise ValueError('unknown fusion backend')
    if workers<1 or interval<0:raise ValueError('invalid worker/checkpoint setting')
    BACKEND=backend;RESIDENT=None
    START=time.monotonic();PEAK=0;RUN_ROOT=Path(out);HALF_WORKERS=half_workers;CP.STOP=False;CP.REQUEST=False
    design_path=Path(design_path).resolve();design=json.loads(design_path.read_text())
    from nested_insertions import specification
    if algebraic_insertions not in (False,True,'separate','joint'):
        raise ValueError('Unknown algebraic insertion method.')
    INSERTION_METHOD=('joint' if algebraic_insertions is True else algebraic_insertions or 'ordinary')
    NESTED_SPEC=(specification(design,require_nested=INSERTION_METHOD=='joint')
                 if INSERTION_METHOD!='ordinary' else None)
    if INSERTION_METHOD!='ordinary' and NESTED_SPEC is None:
        raise ValueError("Algebraic meridian insertion requires a compatible shared cut.")
    if 'transported_meridian' in design:
        if NESTED_SPEC is None:raise ValueError('Longitude-only design requires algebraic meridian insertion.')
        reuse_prefixes=False  # Both slopes already share the same two contractions.
    from prefixes import plan
    if reuse_prefixes is None:reuse_prefixes='cutouts' in design
    if reuse_prefixes and half_workers>1:raise ValueError('prefix reuse requires the single coordinator half schedule')
    REUSE_PLAN=plan(design) if reuse_prefixes else {}
    OUT=Path(out)/'results'
    pin=source_pin(__file__,[HERE,ROOT/'twobridge',ROOT/'deployment/aws_sage'],[design_path])
    pin['execution']={'backend':backend,'resident_workers':workers if backend=='resident' else None,
                      'single_tree_insertions':NESTED_SPEC is not None and INSERTION_METHOD=='joint',
                      'insertion_method':INSERTION_METHOD if NESTED_SPEC is not None else 'ordinary'}
    STORE=CP.Store(Path(out)/'checkpoints',pin);RESULTS=CP.Results(OUT,STORE.identity)
    POOL=EventPool(max(workers,half_workers),threshold,mode,reserve,partition,CP.Results(Path(out)/'tasks',STORE.identity) if task_cache else None,transport,parallel_stage);RESERVE=reserve;CEILING=ceiling;INTERVAL=interval;HALF_FIRST=half_first
    try:
        freeze_sources(pin,RUN_ROOT/'source')
        if (OUT/'result.json.receipt.json').exists():
            receipt=RESULTS.load('result.json')
            return {s:matrix(K,RESULTS.load(s+'_matrix.json')) for s in ('U','V')},receipt
        if legacy:
            from legacy import import_phase
            for head in sorted((Path(legacy)/'checkpoints').glob('*.head.json')):
                key=head.name[:-10]
                if not STORE._head(key).exists():import_phase(legacy,key,STORE)
        # Each slide family uses its base closure's weights for every gamma
        # power; slides remain prerequisites of U publication.
        slides,slide_evaluation=compute_slide_families(design)
        def yp(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
        rank=design['rank'];reducer=SlideReducer(rank,{rank+j:yp(slides['right'][j])-yp(slides['left'][j]) for j in range(2*rank-2)})
        matrices={};publication=[]
        for side in ('U','V'):
            if side=='V' and not (OUT/'U_matrix.json.receipt.json').exists():raise RuntimeError('U must be durably published first')
            values=compute(side,design['designs'][side]);slope=design['designs'][side].get('slope',0 if side=='U' else 1)
            result=reducer.columns([yp(p) for p in values[:rank]])*(-K(t)**3)**(-design['designs'][side]['surface_writhe']-slope)
            save_result(side+'_matrix.json',[[str(c) for c in row] for row in result.rows()]);matrices[side]=result;publication.append(side)
            emit(side=side,phase='matrix_saved')
            if through=='U':return matrices,{'through':'U','publication_order':publication}
        receipt={'complete':True,'current_attempt_seconds':time.monotonic()-START,'publication_order':publication,'peak_fusion_states':PEAK,**memory_snapshot(),'source_pin':pin,'execution':{'backend':backend,'workers':workers,'half_workers':half_workers,'mode':mode,'transport':transport,'parallel_stage':parallel_stage,'task_cache':task_cache,'reuse_prefixes':reuse_prefixes,'threshold':threshold,'single_tree_insertions':NESTED_SPEC is not None and INSERTION_METHOD=='joint','insertion_method':INSERTION_METHOD if NESTED_SPEC is not None else 'ordinary'},'prefix_plan':REUSE_PLAN,'resumed_phases':STORE.resumed,'events':POOL.events+(RESIDENT.events if RESIDENT else []),'AWS_used':False,'annihilation_test_started':False}
        receipt['slide_evaluation']=slide_evaluation
        save_result('result.json',receipt);emit(status='complete')
        return matrices,receipt
    finally:
        if RESIDENT is not None:RESIDENT.close()
        POOL.close()
        attempt={'elapsed_seconds':time.monotonic()-START,'ended_unix':time.time(),'resumed_phases':STORE.resumed,**memory_snapshot()}
        attempts=Path(out)/'attempts';attempts.mkdir(exist_ok=True)
        CP.atomic(attempts/(str(time.time_ns())+'.json'),CP.canonical(attempt))
        STORE.close()

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--design',required=True);p.add_argument('--out',required=True)
    p.add_argument('--backend',choices=('resident','central'),default='resident')
    p.add_argument('--reuse-prefixes',action='store_true',default=None)
    p.add_argument('--parallel-stage',choices=['all','fuse','crossing'],default='all')
    p.add_argument('--transport',choices=['structural','native'],default='structural')
    p.add_argument('--no-task-cache',action='store_true')
    p.add_argument('--half-workers',type=int,choices=[1,2],default=1);p.add_argument('--partition',choices=['destination','source'],default='destination');p.add_argument('--workers',type=int,default=1);p.add_argument('--threshold',type=int,default=4096);p.add_argument('--mode',choices=['ordinary','cleared'],default='ordinary')
    p.add_argument('--checkpoint-seconds',type=float,default=480);p.add_argument('--reserve-gib',type=float,default=2);p.add_argument('--memory-gib',type=float);p.add_argument('--half-first',action='store_true');p.add_argument('--import-legacy')
    a=p.parse_args();execute(a.design,a.out,a.workers,a.mode,a.threshold,a.checkpoint_seconds,int(a.reserve_gib*2**30),None if a.memory_gib is None else int(a.memory_gib*2**30),a.half_first,a.import_legacy,a.partition,a.half_workers,not a.no_task_cache,a.transport,a.parallel_stage,a.reuse_prefixes,backend=a.backend)
