"""Reconstruct U and V from one common left frontier and one right frontier.

The local meridian is one fusion-space full twist. Powers of gamma use the
existing block-channel character. Internal x,y mean alpha,gamma, respectively.
"""
from pathlib import Path
import sys
import time

RUNTIME=Path(__file__).resolve().parent/'symbolic_fusion_runtime'
sys.path.insert(0,str(RUNTIME))
import generic as G
from meridian import full_twist
from resident import fuse_local
from run import fused_norm
from descent import descend
from quantum_longitude import K,t,x,Y,SlideReducer


def reconstruct(design, slide_rows, *, verify_local=False, progress=None):
    """Build all columns over Q(t,alpha), using no reference U/V entries."""
    started=time.monotonic();stats={'common_left_evaluations':1,'common_right_evaluations':1,
        'separate_V_left_evaluations':0,'full_twist_applications':1,'gamma_insertions':'channel eigenvalues',
        'single_tree_insertions':False,'meridian_action':'recouple, full-twist eigenvalues, recouple back'}
    def emit(phase, **kw):
        if progress:progress(dict(phase=phase,seconds=round(time.monotonic()-started,3),**kw))
    def contract(events, name, initial=None, reverse=False):
        colors,states=initial if initial is not None else ((G.aa,G.aa),{(G.bb+G.bb,):G.F(1)})
        for index,event in enumerate(events):
            colors,states=G.serial_step(colors,states,event,reverse)
            if (index+1)%5==0 or index+1==len(events):
                emit(name,event=index+1,total=len(events),states=len(states))
        return colors,states
    cutouts=design['cutouts'];prefix=cutouts['common_prefix'];middle=cutouts['common_middle']
    right_word=cutouts['common_right'];meridian=cutouts['meridian'];marker=cutouts['gamma']
    if (len(meridian)!=2 or meridian[0]!=meridian[1] or meridian[0][0]!='crossing'):
        raise ValueError('Expected exactly one full twist at the shared frontier.')
    for side in ('U','V'):
        expected=prefix+(meridian if side=='V' else [])+middle+[marker]+right_word
        if expected!=design['designs'][side]['diagram']['instructions']:
            raise ValueError('Shared pieces do not reconstruct the original '+side+' word.')
    colors,common=contract(prefix,'common_left')
    twisted_colors,twisted=full_twist(colors,common,*meridian[0][1:])
    emit('algebraic_meridian',states=len(twisted))
    if verify_local:
        direct=contract(meridian,'local_crossing_reference',(colors,common))
        if direct!=(twisted_colors,twisted):raise AssertionError('Full twist differs from the two crossing events.')
        stats['local_crossing_comparison']='exact equality'
    lefts={'U':contract(middle,'middle_U',(colors,common)),
           'V':contract(middle,'middle_V',(twisted_colors,twisted))}
    rc,right=contract(list(reversed(right_word)),'common_right',reverse=True)
    p,n=marker[1:]
    right=fuse_local(rc,right,p,n)
    emit('right_fused',states=len(right))
    moments={};weights={}
    for side,(lc,left) in lefts.items():
        if lc!=rc:raise ValueError('Left and right frontier colors differ.')
        left=fuse_local(lc,left,p,n)
        channels={}
        from tuple_indices import BlockLayout
        layout=BlockLayout(lc,p,n)
        for state,value in left.items():
            if state in right:
                channel=layout.channel(state)
                channels[channel]=channels.get(channel,G.F(0))+value*right[state]*fused_norm(lc,state,p,n)
        entry=design['designs'][side]
        channels={ch:c*(-G.A**3)**entry['framing'] for ch,c in channels.items() if c}
        weights[side]=channels
        emit('weights_'+side,channels=len(channels),states=len(left))
        columns=[]
        for j in range(design['rank']):
            value=sum((c*(-G.power(ch+ch+2)-1/G.power(ch+ch+2))**j for ch,c in channels.items()),G.F(0))
            raw=descend(value)
            if entry.get('mirror_A'):raw={(-a,b,bp,d):c for (a,b,bp,d),c in raw.items()}
            columns.append(raw)
            emit('moment_'+side,power=j,terms=len(raw))
        moments[side]=columns
    def polynomial(raw):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in raw.items()))
    reducer=SlideReducer(design['rank'],{int(k):Y(v) for k,v in slide_rows.items()})
    matrices={}
    for side in ('U','V'):
        entry=design['designs'][side];slope=entry.get('slope',int(side=='V'))
        matrices[side]=reducer.columns([polynomial(v) for v in moments[side]])*(-K(t)**3)**(-entry['surface_writhe']-slope)
    stats['elapsed_seconds']=time.monotonic()-started
    stats['full_twist_position']=meridian[0][1];stats['full_twist_sign']=meridian[0][2]
    return matrices,moments,weights,stats
