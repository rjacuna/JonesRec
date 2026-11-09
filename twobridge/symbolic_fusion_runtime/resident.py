"""Experimental worker-owned exact frontiers, with local peer shuffle files.

Native pickle is private recomputable IPC only. Durable checkpoints use the
existing verified structural codec and a manifest committed after all shards.
The coordinator receives metadata and final channel weights, never frontiers.
"""
import hashlib,json,multiprocessing,os,pickle,shutil,tempfile,time,traceback
from multiprocessing.connection import wait
from pathlib import Path
import generic as G
import tuple_indices as TI
from generic import L,F,aa,bb
import checkpoints as C
from kernels import next_colors
from resident_admission import ResidentAdmission
VERSION='worker-resident-v1.2.0'


def owner(state,workers):
    return int.from_bytes(hashlib.blake2b(C.canonical(state),digest_size=8).digest(),'little')%workers


def write_peer(path,rows):
    if not rows:return 0
    tmp=path.with_suffix('.tmp')
    with tmp.open('wb') as f:pickle.dump([(tuple(tuple(v) for v in state),co) for state,co in rows],f,pickle.HIGHEST_PROTOCOL)
    os.replace(tmp,path)
    return path.stat().st_size


def read_peers(directory,rank,workers,tag=''):
    out={};read=0
    for src in range(workers):
        path=directory/f'{tag}{src}-{rank}.bin'
        if not path.exists():continue
        read+=path.stat().st_size
        with path.open('rb') as f:
            while f.peek(1):
                rows=pickle.load(f)
                for state,co in rows:
                    state=tuple(L(*v) for v in state)
                    previous=out.get(state);out[state]=co if previous is None else previous+co
    return {s:c for s,c in out.items() if c},read


def fuse_local(colors,states,p,n):
    layout=TI.BlockLayout(colors,p,n)
    groups={};out={}
    for s,v in states.items():
        prefix,local,suffix=layout.split(s)
        groups.setdefault((prefix,suffix),{})[local]=v
    for (prefix,suffix),group in groups.items():
        for stage in range(n-1):
            new={}
            for local,v in group.items():
                u,prev,old,following,terminal=layout.parameters(prefix,local,suffix,stage)
                for e in G.intersect(prev,following,u,terminal):
                    co=G.recouple(u,prev,old,following,terminal,e)
                    if co:
                        key=TI.replace(local,stage,e);term=v*co;prior=new.get(key);new[key]=term if prior is None else prior+term
            group={s:c for s,c in new.items() if c}
        for local,v in group.items():out[layout.join(prefix,local,suffix)]=v
    return out


def actor(conn,rank,workers,root,pin):
    root=Path(root);store=C.Store(root/'actors'/str(rank)/'checkpoints',pin)
    frontiers={};pending={};indices={};colors={};read_bytes=0;written_bytes=0
    try:
        conn.send({'ready':rank})
        while True:
            command=conn.recv();op=command['op'];key=command.get('key')
            if op=='close':conn.send({'closed':rank});return
            if op=='initial':
                if key not in frontiers:
                    s=(bb+bb,);frontiers[key]={s:F(1)} if owner(s,workers)==rank else {};colors[key]=(aa,aa);indices[key]=0
                result={'index':indices[key],'colors':tuple(tuple(c) for c in colors[key]),'states':len(frontiers[key])}
            elif op=='clone':
                frontiers[key]=frontiers[command['source']].copy();colors[key]=colors[command['source']];indices[key]=indices[command['source']]
                result={'states':len(frontiers[key])}
            elif op=='import_external':
                from sage.rings.fraction_field_element import FractionFieldElement
                source=Path(command['source']);head=command['head'];values={}
                for item in head['chunks'][rank::workers]:
                    if Path(item['file']).name!=item['file']:raise ValueError('invalid source chunk path')
                    rows,pairs=C.decode_native_chunk((str(source/item['file']),item))
                    coefficients=[FractionFieldElement(F,a,b,coerce=False,reduce=False) for a,b in pairs]
                    for state,index in rows:
                        state=tuple(L(*v) for v in state)
                        if state in values:raise ValueError('duplicate imported state')
                        values[state]=coefficients[index]
                frontiers[key]=values;colors[key]=tuple(L(*v) for v in head['meta']['colors']);indices[key]=head['meta']['index']
                result={'states':len(values),'index':indices[key],'rank':rank}
            elif op=='map':
                directory=Path(command['directory']);kind=command['kind'];bins=[[] for _ in range(workers)]
                if kind in ('event','meridian'):
                    import itertools
                    handles={};iterator=iter(frontiers[key].items());count=0
                    rc=(next_colors(colors[key],command['event'],command['reverse'])
                        if kind=='event' else colors[key])
                    try:
                        while batch:=list(itertools.islice(iterator,int(os.environ.get('RESIDENT_BATCH_ROWS','32')))):
                            if kind=='event':
                                actual,values=G.serial_step(colors[key],dict(batch),command['event'],command['reverse'])
                            else:
                                from meridian import full_twist
                                actual,values=full_twist(colors[key],dict(batch),command['position'],command['sign'])
                            if actual!=rc:raise ValueError('streamed boundary mismatch')
                            bins=[[] for _ in range(workers)]
                            for state,value in values.items():bins[owner(state,workers)].append((tuple(tuple(v) for v in state),value))
                            for dst,rows in enumerate(bins):
                                if not rows:continue
                                if dst not in handles:handles[dst]=(directory/f'{rank}-{dst}.tmp').open('wb')
                                pickle.dump(rows,handles[dst],pickle.HIGHEST_PROTOCOL)
                            count+=len(values);del values,bins,batch
                        size=0
                        for dst,f in handles.items():
                            f.flush();os.fsync(f.fileno());f.close();path=directory/f'{rank}-{dst}.bin'
                            os.replace(directory/f'{rank}-{dst}.tmp',path);size+=path.stat().st_size
                    finally:
                        for f in handles.values():f.close()
                    pending[key]=rc;result={'states':count,'bytes_written':size};written_bytes+=size
                else:
                    values=frontiers[key]
                    layout=TI.BlockLayout(colors[key],command['p'],command['n']) if kind=='fusion' else None
                    for state,value in values.items():
                        if layout is not None:
                            prefix,_,suffix=layout.split(state);group=(prefix,suffix)
                        else:group=state
                        bins[owner(group,workers)].append((state,value))
                    size=sum(write_peer(directory/f"{command.get('tag','')}{rank}-{dst}.bin",rows) for dst,rows in enumerate(bins))
                    written_bytes+=size;result={'states':len(values),'bytes_written':size};del values,bins
            elif op=='release_input':
                frontiers[key]={};G.clear_caches()
                import gc,ctypes
                gc.collect()
                if os.name=='posix':
                    try:ctypes.CDLL(None).malloc_trim(0)
                    except AttributeError:pass
                result={}
            elif op=='reduce':
                values,size=read_peers(Path(command['directory']),rank,workers);read_bytes+=size
                if command['kind']=='event':
                    rc=pending.pop(key);frontiers[key]=values;colors[key]=rc;indices[key]+=1
                elif command['kind']=='meridian':
                    colors[key]=pending.pop(command['source']);frontiers[key]=values;indices[key]=1
                else:
                    source=command['source'];colors[key]=colors[source];indices[key]=1
                    frontiers[key]=fuse_local(colors[key],values,command['p'],command['n'])
                result={'states':len(frontiers[key]),'index':indices[key],'bytes_read':size}
            elif op=='weights':
                from run import fused_norm,block_channel
                left,size=read_peers(Path(command['directory']),rank,workers,'L');read_bytes+=size
                right,size=read_peers(Path(command['directory']),rank,workers,'R');read_bytes+=size
                p,n=command['p'],command['n'];weights={};rc=colors[command['left']]
                if 'meridian_sign' in command:
                    from nested_insertions import weights as nested_weights
                    if rc!=colors[command['right']]:raise ValueError('Left and right frontier colors differ.')
                    families=nested_weights(rc,left,right,p,n,command['meridian_sign'],fused_norm)
                    result={'families':{s:[(tuple(ch),c) for ch,c in row.items()] for s,row in families.items()},
                            'matched_states':sum(s in right for s in left)}
                else:
                    for state,value in left.items():
                        if state in right:
                            ch=block_channel(rc,state,p,n);term=value*right[state]*fused_norm(rc,state,p,n);old=weights.get(ch)
                            weights[ch]=term if old is None else old+term
                    result={'weights':[(tuple(ch),c) for ch,c in weights.items()],'matched_states':sum(s in right for s in left)}
            elif op=='checkpoint':
                storage_key=key+'@'+str(indices[key])
                h=store.save(storage_key,{'colors':[list(c) for c in colors[key]],'states':frontiers[key],
                    'index':indices[key],'complete':command['complete'],'peak_states':len(frontiers[key])})
                result={'rank':rank,'head':str(store._head(storage_key).relative_to(root)),'sha256':h['manifest_sha256'],'rows':h['rows'],'index':indices[key]}
            elif op=='restore':
                storage_key=command['head_keys'][rank]
                head=json.loads(store._head(storage_key).read_text())
                if head['manifest_sha256']!=command['head_shas'][rank]:raise ValueError('shard does not match committed global manifest')
                obj=store.load(storage_key)
                if obj is None:raise ValueError('missing shard checkpoint')
                frontiers[key]=obj['states'];colors[key]=tuple(L(*c) for c in obj['colors']);indices[key]=obj['index']
                result={'rank':rank,'states':len(frontiers[key]),'index':indices[key]}
            elif op=='prune':
                keep=set(command['heads'][rank])
                for path in store.path.glob('*.head.json'):
                    if path.name not in keep:path.unlink()
                store.sweep_orphans();result={}
            elif op=='digest':
                # Verification only: serialize canonical rows without gathering values.
                h=hashlib.sha256()
                for s,c in sorted(frontiers[key].items()):h.update(C.canonical([[list(v) for v in s],C.encode_fraction(c)]))
                result={'rows':len(frontiers[key]),'sha256':h.hexdigest()}
            elif op=='drop':
                for name in list(frontiers):
                    if name.startswith(command['prefix']):frontiers.pop(name);colors.pop(name);indices.pop(name)
                result={}
            else:raise ValueError(op)
            if op in ('map','reduce','weights','restore','import_external'):
                from resources import memory_snapshot
                snap=memory_snapshot();result.update(rss_bytes=snap['process_tree_rss_bytes'],peak_rss_bytes=snap['peak_rss_bytes'])
            conn.send({'ok':True,**result})
    except BaseException as error:
        try:conn.send({'error':repr(error),'traceback':traceback.format_exc()})
        except (OSError,EOFError):pass
    finally:store.close();conn.close()


class Resident:
    def __init__(self,root,pin,workers,reserve=4*2**30,interval=480):
        if workers<1 or interval<0:raise ValueError('invalid resident configuration')
        self.root=Path(root);self.root.mkdir(parents=True,exist_ok=True);self.lock=C.Lock(self.root/'coordinator.lock');self.closed=False;self.workers=workers;self.reserve=reserve
        self.connections=[];self.processes=[];self.epoch=0;self.phases={};self.events=[];self.peak_states=0;self.interval=interval
        self.peer_bytes=0;self.frontier_bytes_through_coordinator=0;self.context=multiprocessing.get_context('spawn')
        self.admission=ResidentAdmission(workers,reserve);self.command_sequence=0;self.released=set();self.last_admission_report=0
        try:
            configuration={'workers':workers,'pin_sha256':hashlib.sha256(C.canonical(pin)).hexdigest()}
            path=self.root/'configuration.json'
            if path.exists() and json.loads(path.read_text())!=configuration:raise ValueError('resident worker count/source changed; use a new run directory')
            if not path.exists():C.atomic(path,C.canonical(configuration))
            telemetry=self.root/'admission.json'
            if telemetry.exists():
                prior=json.loads(telemetry.read_text())
                self.admission=ResidentAdmission(workers,reserve,limit=min(workers,max(1,prior['active_limit'])),estimate=max(self.admission.estimate,prior.get('estimate_bytes',0)),last_growth=time.monotonic())
            for rank in range(workers):
                parent,child=self.context.Pipe();p=self.context.Process(target=actor,args=(child,rank,workers,str(self.root),pin))
                p.start();child.close();self.connections.append(parent);self.processes.append(p)
            for c in self.connections:
                msg=c.recv()
                if 'error' in msg:raise RuntimeError(msg)
        except BaseException:
            self.close();raise
    def all(self,**command):
        from resources import memory_snapshot
        snapshot=memory_snapshot()
        if command['op'] not in ('checkpoint','prune') and (C.STOP or snapshot['available_bytes']<self.reserve):
            key=command.get('key')
            # Between map/reduce commands the retained frontier is still the
            # last complete event. Save it before a planned stop if space permits.
            if command['op'] in ('map','reduce') and command.get('kind')=='event' and key in self.phases and key not in self.released and snapshot['available_bytes']>=2**30:
                self.checkpoint(key,False)
            raise SystemExit(75)
        heavy=command['op'] in ('map','reduce','weights','restore','import_external')
        queue=list(range(self.workers));pending=set();results=[None]*self.workers
        self.command_sequence+=1;sequence=self.command_sequence
        while pending or queue:
            snap=memory_snapshot();now=time.monotonic()
            if heavy:
                old=self.admission.limit
                self.admission=self.admission.update(snap['available_bytes'],snap.get('cgroup_limit_bytes') or snap.get('host_total_bytes',snap['available_bytes']+snap['process_tree_rss_bytes']),now)
                if old!=self.admission.limit:print(json.dumps({'phase':'resident_admission','operation':command['op'],'key':command.get('key'),'active_limit':self.admission.limit,'previous_limit':old,'inflight':len(pending),'available_bytes':snap['available_bytes'],'completed_tasks':len(self.admission.completed)}),flush=True)
                if old!=self.admission.limit or now-self.last_admission_report>=10:
                    C.atomic(self.root/'admission.json',C.canonical({'unix':time.time(),'operation':command['op'],'key':command.get('key'),'active_limit':self.admission.limit,'maximum':self.workers,'inflight':len(pending),'queued':len(queue),'available_bytes':snap['available_bytes'],'completed_tasks':len(self.admission.completed),'estimate_bytes':self.admission.estimate}));self.last_admission_report=now
            while queue and (not heavy or self.admission.may_dispatch(snap['available_bytes'],len(pending))):
                rank=queue.pop(0);c=self.connections[rank];c.send(command);pending.add(c)
            if not pending and queue:
                key=command.get('key')
                if key in self.phases and key not in self.released and snap['available_bytes']>=2**30:self.checkpoint(key,False)
                raise MemoryError('insufficient headroom for one resident task; no automatic retry')
            for c in wait(pending,timeout=.2):
                msg=c.recv()
                if 'error' in msg:raise RuntimeError(msg)
                rank=self.connections.index(c);results[rank]=msg;pending.remove(c)
                if heavy:self.admission=self.admission.finished((sequence,rank) if command['op'] in ('map','reduce','weights') else None,max(256*2**20,msg.get('peak_rss_bytes',0)-msg.get('rss_bytes',0)))
        self.peer_bytes+=sum(r.get('bytes_written',0) for r in results)
        return results
    def directory(self):
        self.epoch+=1
        root=self.root/'shuffle';root.mkdir(exist_ok=True)
        # A crashed map/reduce may leave peer files behind. Never reopen that
        # incomplete shuffle on restart or mistake it for the next event.
        return Path(tempfile.mkdtemp(prefix=str(self.epoch)+'-',dir=root))
    def import_external(self,key,source):
        source=Path(source);pin=json.loads((source/'identity.json').read_text())
        store=C.Store(source,pin,lock=False)
        try:
            head=json.loads(store._head(key).read_text());store._verify_manifest(head)
            if head['payload']!='states':raise ValueError('expected state frontier')
            rows=self.all(op='import_external',key=key,source=str(source),head=head)
            if sum(r['states'] for r in rows)!=head['rows']:raise ValueError('import total mismatch')
            self.phases[key]={'index':head['meta']['index']}
            C.atomic(self.root/(key+'.import.json'),C.canonical({'source_manifest_sha256':head['manifest_sha256'],'source_identity':head['identity'],'index':head['meta']['index'],'rows':head['rows'],'workers':self.workers,'chunk_hashes_checked':True}))
            return rows
        finally:store.close()
    def checkpoint(self,key,complete):
        if key in self.released:raise ValueError('cannot publish an incomplete reduced frontier')
        path=self.root/(key+'.manifest.json')
        if path.exists():
            old=json.loads(path.read_text())
            unsigned={k:v for k,v in old.items() if k!='sha256'}
            if hashlib.sha256(C.canonical(unsigned)).hexdigest()!=old.get('sha256'):raise ValueError('global manifest hash')
            if old['index']==self.phases[key]['index'] and old['complete']==complete:return
        reports=self.all(op='checkpoint',key=key,complete=complete)
        body={'schema':'resident-layer-v1','key':key,'workers':self.workers,'shards':reports,'index':self.phases[key]['index'],'complete':complete}
        body['sha256']=hashlib.sha256(C.canonical(body)).hexdigest()
        C.atomic(self.root/(key+'.manifest.json'),C.canonical(body))
        heads=[[] for _ in range(self.workers)]
        for path in self.root.glob('*.manifest.json'):
            for row in json.loads(path.read_text())['shards']:heads[row['rank']].append(Path(row['head']).name)
        self.all(op='prune',heads=heads)
    def contract(self,key,events,reverse,reuse):
        if key not in self.phases and (self.root/(key+'.manifest.json')).exists():self.restore(key)
        rows=self.all(op='initial',key=key);index=rows[0]['index'];self.phases[key]={'index':index,'colors':rows[0]['colors']}
        saved=time.monotonic();first=not (self.root/(key+'.manifest.json')).exists()
        for i in range(index,len(events)):
            if first:self.checkpoint(key,False)
            directory=self.directory();started=time.monotonic()
            self.all(op='map',key=key,directory=str(directory),kind='event',event=events[i],reverse=reverse)
            self.all(op='release_input',key=key);self.released.add(key)
            reports=self.all(op='reduce',key=key,directory=str(directory),kind='event')
            self.released.discard(key)
            shutil.rmtree(directory);count=sum(r['states'] for r in reports);self.peak_states=max(self.peak_states,count)
            self.phases[key]['index']=i+1
            for witness in reuse.get(key,{}).get(i+1,[]):
                target=witness['target'];self.all(op='clone',key=target,source=key);self.phases[target]={'index':i+1}
                self.checkpoint(target,witness.get('complete',True))
            self.events.append({'phase':key,'event':i+1,'states':count,'seconds':time.monotonic()-started})
            print(json.dumps({'resident_phase':key,'event':i+1,'total':len(events),'states':count,'seconds':time.monotonic()-started}),flush=True)
            if first or C.REQUEST or time.monotonic()-saved>=self.interval:
                self.checkpoint(key,i+1==len(events));saved=time.monotonic();C.REQUEST=False;first=False
                print(json.dumps({'resident_phase':key,'checkpoint':i+1,'total':len(events)}),flush=True)
            if C.STOP:
                self.checkpoint(key,i+1==len(events));raise SystemExit(75)
        self.checkpoint(key,True)
        return key
    def fuse(self,key,p,n):
        target=key+'-fused'
        if (self.root/(target+'.manifest.json')).exists():self.restore(target);return target
        directory=self.directory()
        self.all(op='map',key=key,directory=str(directory),kind='fusion',p=p,n=n)
        reports=self.all(op='reduce',key=target,source=key,directory=str(directory),kind='fusion',p=p,n=n)
        shutil.rmtree(directory);self.phases[target]={'index':1};self.peak_states=max(self.peak_states,sum(r['states'] for r in reports))
        self.checkpoint(target,True);return target
    def evaluate(self,side,design,reuse):
        events=design['diagram']['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop');p,n=events[cut][1:]
        left=self.contract(side+'-left',events[:cut],False,reuse);lf=self.fuse(left,p,n)
        right=self.contract(side+'-right',list(reversed(events[cut+1:])),True,reuse);rf=self.fuse(right,p,n)
        directory=self.directory()
        self.all(op='map',key=lf,directory=str(directory),kind='join',tag='L')
        self.all(op='map',key=rf,directory=str(directory),kind='join',tag='R')
        reports=self.all(op='weights',directory=str(directory),left=lf,right=rf,p=p,n=n)
        shutil.rmtree(directory);weights={}
        for report in reports:
            for ch,value in report['weights']:
                ch=L(*ch)
                old=weights.get(ch);weights[ch]=value if old is None else old+value
        return {ch:c for ch,c in weights.items() if c}
    def evaluate_nested(self,spec):
        """One left/right contraction and one join for both peripheral inputs."""
        p,n=spec['p'],spec['n']
        left=self.contract('joint-left',spec['prefix'],False,{})
        lf=self.fuse(left,p,n)
        right=self.contract('joint-right',list(reversed(spec['right'])),True,{})
        rf=self.fuse(right,p,n)
        directory=self.directory()
        self.all(op='map',key=lf,directory=str(directory),kind='join',tag='L')
        self.all(op='map',key=rf,directory=str(directory),kind='join',tag='R')
        reports=self.all(op='weights',directory=str(directory),left=lf,right=rf,
                         p=p,n=n,meridian_sign=spec['sign'])
        shutil.rmtree(directory);families={'U':{},'V':{}}
        for report in reports:
            for side,rows in report['families'].items():
                for ch,value in rows:
                    ch=L(*ch);old=families[side].get(ch)
                    families[side][ch]=value if old is None else old+value
        self.events.append({'phase':'joint_insertions','common_left_evaluations':1,
                            'common_right_evaluations':1,'separate_V_left_evaluations':0,
                            'insertion_recouplings':0})
        return {s:{ch:c for ch,c in row.items() if c} for s,row in families.items()}
    def evaluate_separate_insertions(self,spec):
        """Recouple the meridian at the existing cut, without a joint tree."""
        p,n=spec['p'],spec['n']
        left=self.contract('algebraic-left',spec['prefix'],False,{})
        twisted='algebraic-V-left'
        if (self.root/(twisted+'.manifest.json')).exists():
            self.restore(twisted)
        else:
            directory=self.directory()
            self.all(op='map',key=left,directory=str(directory),kind='meridian',
                     position=spec['position'],sign=spec['sign'])
            reports=self.all(op='reduce',key=twisted,source=left,directory=str(directory),kind='meridian')
            shutil.rmtree(directory);self.phases[twisted]={'index':1}
            self.peak_states=max(self.peak_states,sum(r['states'] for r in reports))
            self.checkpoint(twisted,True)
        lefts={'U':self.fuse(left,p,n),'V':self.fuse(twisted,p,n)}
        right=self.contract('algebraic-right',list(reversed(spec['right'])),True,{})
        rf=self.fuse(right,p,n);families={}
        for side,lf in lefts.items():
            directory=self.directory()
            self.all(op='map',key=lf,directory=str(directory),kind='join',tag='L')
            self.all(op='map',key=rf,directory=str(directory),kind='join',tag='R')
            reports=self.all(op='weights',directory=str(directory),left=lf,right=rf,p=p,n=n)
            shutil.rmtree(directory);weights={}
            for report in reports:
                for ch,value in report['weights']:
                    ch=L(*ch);weights[ch]=weights.get(ch,F(0))+value
            families[side]={ch:c for ch,c in weights.items() if c}
        self.events.append({'phase':'separate_tree_insertions','common_left_evaluations':1,
                            'common_right_evaluations':1,'meridian_method':'recoupling',
                            'single_tree_insertions':False})
        return families
    def restore(self,key):
        manifest=json.loads((self.root/(key+'.manifest.json')).read_text())
        sha=manifest.pop('sha256')
        if hashlib.sha256(C.canonical(manifest)).hexdigest()!=sha:raise ValueError('global manifest hash')
        keys=[Path(row['head']).name[:-10] for row in manifest['shards']]
        shas=[row['sha256'] for row in manifest['shards']]
        rows=self.all(op='restore',key=key,head_keys=keys,head_shas=shas)
        if any(row['index']!=manifest['index'] for row in rows):raise ValueError('incomplete layer barrier')
        self.phases[key]={'index':manifest['index']}
        return rows
    def close(self):
        if self.closed:return
        self.closed=True
        for c,p in zip(self.connections,self.processes):
            if p.is_alive():
                try:c.send({'op':'close'})
                except (OSError,EOFError):pass
        for p in self.processes:
            p.join(timeout=5)
            if p.is_alive():p.terminate();p.join(timeout=5)
        for c in self.connections:c.close()
        self.lock.close()
