"""Reuse by identical event programs, never by recognizing polynomial values.

Induction on deterministic step establishes equality of the raw frontiers:
identical initial boundary, orientation and events imply identical next state.
Framing and insertion eigenvalues are applied later and are not shared here.
"""
import hashlib
from checkpoints import canonical

def programs(design):
    out=[]
    for side in ('left','right','U','V'):
        if side not in design['designs']:continue
        events=design['designs'][side]['diagram']['instructions']
        cut=next(i for i,e in enumerate(events) if e[0]=='block_loop')
        for half,rows,reverse in (('left',events[:cut],False),('right',list(reversed(events[cut+1:])),True)):
            out.append((side+'-'+half,rows,reverse))
    return out

def plan(design):
    entries=programs(design);captures={}
    for i,(source,events,reverse) in enumerate(entries):
        for target,target_events,target_reverse in entries[i+1:]:
            if target_reverse!=reverse or not target_events:continue
            length=min(len(events),len(target_events))
            if events[:length]!=target_events[:length]:continue
            witness={'source':source,'target':target,'events':length,'reverse':reverse,
                     'target_length':len(target_events),'complete':length==len(target_events),
                     'initial_boundary':'(a,a;2b)',
                     'event_sha256':hashlib.sha256(canonical(target_events[:length])).hexdigest()}
            captures.setdefault(source,{}).setdefault(length,[]).append(witness)
    return captures
