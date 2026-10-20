"""Recoverable packed sharing; compact boundary states are the default.

The legacy representation supports explicit old-format runs and source-checked
checkpoint migration. Both representations default to retaining the latest
verified checkpoint. Select representation='legacy' to keep tuple boundary keys.
"""
from prepare_packed_legacy import SCHEMA,save as _save_legacy,load as _load_legacy,capacity as _capacity_legacy,evaluate as evaluate_legacy


def save(store,task,layer,states,metadata):
    from compact_packed import Frontier,save as save_compact
    if isinstance(states,Frontier):return save_compact(store,task,layer,states,metadata)
    return _save_legacy(store,task,layer,states,metadata)


def load(store,task,commit):
    if commit.get('representation')=='compact-boundary-v1':
        from compact_packed import load as load_compact
        return load_compact(store,task,commit)
    return _load_legacy(store,task,commit)


def capacity(states):
    from compact_packed import Frontier
    return states.digit_capacity if isinstance(states,Frontier) else _capacity_legacy(states)


def evaluate(spec,store,*,representation='compact',**options):
    if representation=='compact':
        from compact_packed import evaluate as evaluate_compact
        return evaluate_compact(spec,store,**options)
    if representation=='legacy':return evaluate_legacy(spec,store,**options)
    raise ValueError('unknown packed frontier representation')


def task_identity(spec,sources,*,representation='compact',legacy_task=None):
    if representation=='compact':
        from compact_packed import task_identity as compact_identity
        return compact_identity(spec,sources,legacy_task)
    if representation=='legacy':
        from skein_store import digest
        return SCHEMA+'-'+digest({'spec':spec,'sources':sources})
    raise ValueError('unknown packed frontier representation')


def remap(states,ports):
    """Relabel a verified, order-preserving prefix without copying its pool."""
    from compact_packed import Frontier
    if isinstance(states,Frontier):
        from dataclasses import replace
        boundary=tuple(ports[p] for p in states.boundary)
        if boundary!=tuple(sorted(set(boundary))):raise ValueError('compact prefix map must be strictly increasing')
        return replace(states,boundary=boundary)
    return {tuple((ports[a],ports[b],u,w) for a,b,u,w in key):poly for key,poly in states.items()}
