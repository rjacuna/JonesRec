"""Carry an exact Laurent checkpoint across provenance-only diagram changes.

This retains the original checkpoint's correctness assumption and sources;
it does not independently recalculate that checkpoint.
"""
from skein_store import digest
from skein_checkpoints import load_frontier,save_frontier
from u_laurent_engine import VERSION
from checkpoint_retention import pin_checkpoint,checkpoint_write


def resume_frontier(source,source_task,target,target_task,new_spec):
    binding=source.get(source_task,'input',0)
    if not binding or binding.get('modular') is not False:
        raise ValueError('only integral Laurent column checkpoints can be reused')
    old_spec=source.get(binding['compilation'],'diagram',0)
    if old_spec is None:raise ValueError('missing original compiled diagram')
    if {k:v for k,v in old_spec.items() if k!='design'} != {k:v for k,v in new_spec.items() if k!='design'}:
        raise ValueError('compiled diagram/order differs')
    if {k:v for k,v in old_spec['design'].items() if k!='implementation'} != {k:v for k,v in new_spec['design'].items() if k!='implementation'}:
        raise ValueError('diagram input conventions differ')
    if source.get(source_task,'coefficient_domain',0)!={'diagram':digest(old_spec),'prime':None,'engine':VERSION}:
        raise ValueError('checkpoint coefficient domain differs')
    with checkpoint_write(source,source_task):
        slots=source.slots(source_task,'laurent_frontier')
        if not slots:raise ValueError('no completed source frontier')
        layer=max(map(int,slots));old=source.get(source_task,'laurent_frontier',layer)
        if old['layer']!=layer or not 0<=layer<=len(new_spec['order']):raise ValueError('invalid checkpoint layer')
        states=load_frontier(source,source_task,old)
        pin_checkpoint(source,source_task,'laurent_frontier',layer,'cross-store frontier reuse')
    target.put(target_task,'coefficient_domain',0,{'diagram':digest(new_spec),'prime':None,'engine':VERSION})
    def provenance(new):
        target.put(target_task,'checkpoint_reuse',layer,{
            'source_task':source_task,'source_compilation':binding['compilation'],
            'source_checkpoint':digest(old),'target_checkpoint':digest(new),
            'identical_compiled_diagram_and_order':True,
            'scope':'retains source checkpoint correctness assumption; not independent recalculation'})
    save_frontier(target,target_task,layer,old['peak'],states,before_publish=provenance)
    return layer
