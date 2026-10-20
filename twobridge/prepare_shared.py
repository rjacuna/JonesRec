"""Recoverable exact preparation, with polynomial sharing as the default.

Results and completed frontiers are immutable Store bindings. Cap growth is
an attempt event, never a mathematical exclusion. No matrix or annihilation
calculation is performed here. Use Sage Python, as for the production engine.
"""
import hashlib
from pathlib import Path
import time

import shared_polynomial_burden as shared
import structural_burden as B
from skein_store import digest
from skein_checkpoints import save_frontier, load_frontier
from checkpoint_retention import checkpoint_write,publish_checkpoint

SCHEMA = 'shared-preparation-v1'


def source_identity():
    """Pin the Python source tree, including transitive local dependencies."""
    root=Path(__file__).resolve().parent
    return {p.name:hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.glob('*.py'))}


def task_identity(spec, sources):
    return SCHEMA+'-'+digest({'spec':spec,'sources':sources})


def evaluate(spec, store, *, kernel='packed', **options):
    """Prepare with packed polynomial sharing by default; scalar is retained."""
    if kernel=='packed':
        from prepare_packed import evaluate as packed_evaluate
        return packed_evaluate(spec,store,**options)
    if kernel=='scalar':return evaluate_scalar(spec,store,**options)
    raise ValueError('unknown preparation kernel')


def evaluate_scalar(spec, store, *, initial_slots=2_000_000,
             initial_updates=75_000_000, checkpoint_interval=20,
             progress=None, sources=None):
    """Return (polynomial, receipt), resuming the last committed checkpoint.

    Limits double whenever needed; they are telemetry rather than rejection
    thresholds. A killed process loses at most the uncommitted interval. Source
    or input changes get a different task identity. Readers ignore frontiers
    without their corresponding metadata commit.
    """
    if min(initial_slots,initial_updates,checkpoint_interval)<1:
        raise ValueError('positive caps and checkpoint interval required')
    sources=source_identity() if sources is None else sources
    if source_identity()!=sources:raise RuntimeError('source tree changed before preparation')
    edges=B.U.edges_of(spec)
    if sorted(spec['order'])!=sorted({v for v,h in edges}):
        raise ValueError('order must contain every crossing exactly once')
    task=task_identity(spec,sources)
    for name,sha in sources.items():
        store.put('preparation-sources','python',sha,
                  {'source':(Path(__file__).resolve().parent/name).read_text()})
    store.put(task,'input',0,{'schema':SCHEMA,'spec':spec,'sources':sources,'kernel':'polynomial-sharing'})
    result=store.get(task,'result',0)
    if result is not None:return B.U.decode(result['polynomial']),result
    states={():{(0,0,0,0):1}};layer=0;trace=[];work=prep=0;peak=1
    caps={'slots':int(initial_slots),'updates':int(initial_updates)}
    completed=sorted(map(int,store.slots(task,'checkpoint_commit')))
    if completed:
        layer=completed[-1];meta=store.get(task,'checkpoint_commit',layer)
        manifest=store.get(task,'laurent_frontier',layer)
        if digest(manifest)!=meta['frontier_sha256']:raise ValueError('checkpoint binding mismatch')
        states=load_frontier(store,task,manifest)
        trace=meta['trace'];work=meta['application_updates'];prep=meta['template_updates'];peak=meta['peak_slots']
        caps={k:max(caps[k],meta['caps'][k]) for k in caps}
    done=set(spec['order'][:layer]);started=time.monotonic()

    def report(event,**values):
        record={'event':event,'layer':layer,'work_task':task,**values}
        store.event(task,'preparation_attempt',**record)
        if progress:progress(record)

    def grow(slots,updates):
        observed={'slots':slots,'updates':updates}
        for metric,value in observed.items():
            if value>caps[metric]:
                old=caps[metric]
                while value>caps[metric]:caps[metric]*=2
                report('cap_increased',metric=metric,previous=old,cap=caps[metric],observed=value)

    def checkpoint():
        with checkpoint_write(store,task):
            manifest=save_frontier(store,task,layer,peak,states,retain=False)
            # Publish last; this binding is the commit point for resuming.
            publish_checkpoint(store,task,'checkpoint_commit',layer,{
                'frontier_sha256':digest(manifest),'trace':trace,
                'application_updates':work,'template_updates':prep,
                'peak_slots':peak,'caps':caps})
        report('checkpoint',terms=sum(map(len,states.values())),updates=work+prep)

    report('resumed' if layer else 'started',crossings=len(spec['order']))
    for v in spec['order'][layer:]:
        base=work+prep
        states,row=shared.step(states,v,edges,done,
                              observe=lambda slots,updates:grow(slots,base+updates))
        layer+=1;done.add(v);work+=row['application_updates'];prep+=row['template_updates']
        peak=max(peak,row['live_slots']);trace.append(dict(row,layer=layer))
        if layer%checkpoint_interval==0 or layer==len(spec['order']):checkpoint()
    if not set(states)<={()}:raise ValueError('nonempty final boundary')
    out=states.get((),{})
    for factor in [B.quotient(B.U.decode(spec['factor'])),B.quotient(B.G.factor_loops(spec['loops']).d)]:
        work+=len(out)*len(factor);grow(peak,work+prep);out=B.U.multiply(out,factor)
    if source_identity()!=sources:raise RuntimeError('source tree changed during preparation; result not published')
    result={'schema':SCHEMA,'task':task,'spec_sha256':digest(spec),
            'source_sha256':digest(sources),'kernel':'polynomial-sharing',
            'polynomial':B.U.encode(out),'application_updates':work,
            'template_updates':prep,'total_updates_including_templates':work+prep,
            'peak_frontier_monomial_slots':peak,'trace':trace,
            'extra_interning_and_template_memory_measured':False,
            'matrices_computed':False,'annihilation_started':False}
    store.put(task,'result',0,result)
    report('completed',updates=work+prep,terms=len(out),seconds=time.monotonic()-started)
    return out,result
