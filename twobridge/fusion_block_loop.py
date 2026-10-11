"""An annular colored core acts diagonally after fusing its enclosed block.

Three F moves fuse four consecutive objects, apply the meridian-loop
eigenvalue S_j(-A^(2d+2)-A^(-2d-2)), then undo those moves. No colored
cup, cap, or extra core strands are introduced.
"""
from mixed_fusion_tree import KL


def channels(a,b):return range(abs(a-b),a+b+1,2)


def transition(group,u,colors,total,stage,inverse=False):
    a,b,c,d=colors;out={}
    for (i,j,k),value in group.items():
        if not inverse:
            if stage==0:
                changes=((e,j,k,KL.recouple(u,a,i,b,j,e)) for e in channels(a,b) if KL.admissible(u,e,j))
            elif stage==1:
                changes=((i,e,k,KL.recouple(u,i,j,c,k,e)) for e in channels(i,c) if KL.admissible(u,e,k))
            else:
                changes=((i,j,e,KL.recouple(u,j,k,d,total,e)) for e in channels(j,d) if KL.admissible(u,e,total))
        else:
            if stage==2:
                changes=((i,j,e,KL.recouple(j,d,k,total,u,e)) for e in channels(u,j) if KL.admissible(e,d,total))
            elif stage==1:
                changes=((i,e,k,KL.recouple(i,c,j,k,u,e)) for e in channels(u,i) if KL.admissible(e,c,k))
            else:
                changes=((e,j,k,KL.recouple(a,b,i,j,u,e)) for e in channels(u,a) if KL.admissible(e,b,j))
        for aa,bb,cc,coefficient in changes:
            if coefficient:
                key=aa,bb,cc;out[key]=out.get(key,KL.R(0))+value*coefficient
    return {key:value for key,value in out.items() if value}


def colored_weight(color,d):
    value=-(KL.A**(2*d+2)+KL.A**(-2*d-2));a=KL.R(1);b=value
    for j in range(color):a,b=b,value*b-a
    return a


def apply_loop(colors,vector,p,length,color=1,weight=None):
    if length!=4:raise ValueError('four-object implementation required')
    weight=(lambda d:colored_weight(color,d)) if weight is None else weight
    if p==0:
        return {state:value*weight(state[length-2]) for state,value in vector.items()}
    groups={}
    for state,value in vector.items():
        prefix=state[:p-1];suffix=state[p+length-2:]
        group=groups.setdefault((prefix,suffix),{})
        group[state[p-1:p+length-2]]=value
    out={};block=tuple(colors[p:p+length])
    for (prefix,suffix),group in groups.items():
        u=prefix[-1] if prefix else colors[0];total=suffix[0]
        for stage in range(3):group=transition(group,u,block,total,stage)
        group={s:v*weight(s[-1]) for s,v in group.items() if weight(s[-1])}
        for stage in (2,1,0):group=transition(group,u,block,total,stage,inverse=True)
        for state,value in group.items():out[prefix+state+suffix]=value
    return {state:value for state,value in out.items() if value}
