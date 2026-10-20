"""Bounded symbolic support screening for Morse projection choices.

This is an upper bound on states, because it does not cancel coefficients.
Truncated candidates are explicitly censored; no global optimum is claimed.
"""
import time
from fractions import Fraction
import generic as G
from kernels import transitions,next_colors
from punctured_fusion import compile_morse

def support_cost(diagram,cap=4096):
    events=diagram['instructions'];cut=next(i for i,e in enumerate(events) if e[0]=='block_loop')
    peak=1;updates=0;complete=True;bounds=[]
    for seq,reverse in ((events[:cut],False),(list(reversed(events[cut+1:])),True)):
        colors=(G.aa,G.aa);states={(G.bb+G.bb,)}
        for i,event in enumerate(seq):
            out=set()
            for state in states:
                for target,co in transitions(colors,state,event,reverse):
                    if co:out.add(target);updates+=1
                    if len(out)>cap:break
                if len(out)>cap:break
            peak=max(peak,len(out))
            if len(out)>cap:complete=False;break
            states=out;colors=next_colors(colors,event,reverse)
        bounds.append(len(states))
    return {'peak_support_upper_bound':peak,'transition_count':updates,'complete_support_scan':complete,'cut_support_bounds':bounds}

def directions(curve,shears=(-10,-3,3,10),cap=4096):
    start=time.monotonic();rows=[]
    for shear in shears:
        try:
            d=compile_morse([curve],horizontal_shear=Fraction(shear),loop_slice=Fraction(1,2))
            rows.append({'shear':shear,'diagram':d,**support_cost(d,cap)})
        except (ValueError,AssertionError) as error:
            rows.append({'shear':shear,'rejected':str(error)})
    candidates=[r for r in rows if r.get('complete_support_scan')]
    chosen=min(candidates,key=lambda r:(r['peak_support_upper_bound'],r['transition_count'])) if candidates else None
    return {'seconds':time.monotonic()-start,'candidates':rows,'selected_shear':chosen['shear'] if chosen else None,'not_a_global_minimum':True}
