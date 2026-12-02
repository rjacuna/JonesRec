"""Spaced orthographic box diagrams, with genuine crossing gaps."""
from fractions import Fraction as F
from pathlib import Path
from math import hypot
from jonesrec.visualization.box._parallel_layout import parallel,clearance,cut_underpasses,sub,meridian_steps,parallel_crossing_transition


def _closing_profile(data,which,half_span):
    """Keep the marked common longitude and added positive turn separate."""
    if 'meridian_marking' not in data:
        steps=meridian_steps(int(data['patches'][which]['turns']),half_span)
        return steps,[which]*(len(steps)-1)
    # The source polygons put the common closing path below this vertex.
    # Its final straight edge in U is replaced by the marked +mu turn in V.
    patch=data['patches']['U']['points']
    bottom,split,top=(F(patch[i][2]) for i in (0,-2,-1))
    split=float((split-bottom)/(top-bottom))
    marking=data['meridian_marking']
    steps=[(split*t,off,depth) for t,off,depth in
           meridian_steps(int(marking['base_turns']),half_span/split)]
    roles=['U']*(len(steps)-1)
    turns=int(marking['added_turns']) if which=='V' else 0
    tail=meridian_steps(turns,half_span/(1-split))
    steps.extend((split+(1-split)*t,off,depth) for t,off,depth in tail[1:])
    roles.extend(['meridian' if which=='V' else 'U']*(len(tail)-1))
    return steps,roles


def _projection_layout(data,which,*,with_roles=False):
    import numpy as np
    core=np.array([[float(F(v)) for v in p] for p in data['curves']['plat']])
    raw=np.array([[float(F(v)) for v in p] for p in data['curves']['U']])
    az,el=np.radians([-67,27]);view=np.array([np.cos(el)*np.cos(az),np.cos(el)*np.sin(az),np.sin(el)])
    right=np.array([-np.sin(az),np.cos(az),0]);up=np.cross(view,right)
    matrix=np.stack([right,up,view],axis=1)
    points=core@matrix;radial=raw[:len(core)]@matrix
    base=[tuple(p[:2]) for p in points];base.append(base[0]);zbase=list(points[:,2])+[points[0,2]]
    # Use intrinsic top-face strand spacing, not an incidental near-tangency
    # of the chosen camera, to size the displayed parallel ribbon.
    top=[]
    for a,b in zip(core,np.vstack([core[1:],core[:1]])):
        if abs(a[2]-1)<1e-10 and abs(b[2]-1)<1e-10:
            p,q=tuple(a[:2]),tuple(b[:2])
            if top and top[-1][-1]==p:top[-1].append(q)
            else:top.append([p,q])
    baseline=clearance(top);width=baseline/3
    signs=[]
    for i,(a,b) in enumerate(zip(base,base[1:])):
        dx,dy=sub(b,a);delta=(radial[i,:2]+radial[(i+1)%len(core),:2]-np.array(a)-np.array(b))/2
        signs.append(1 if -dy*delta[0]+dx*delta[1]>=0 else -1)
    copy=parallel(base,[width*s for s in signs])
    radius=float(F(data['patches']['U']['radius']))
    zcopy=list(points[:,2]+(radial[:,2]-points[:,2])*width/radius);zcopy.append(zcopy[0])
    remaining=clearance([base,copy]);expansion=max(2.,1.1*baseline/remaining)
    turns=int(data['patches'][which]['turns'])
    roles=['U' if 'meridian_marking' in data else which]*(len(copy)-1)
    if turns or 'meridian_marking' in data:
        # Match the orientation of the production turn, while drawing its
        # transverse motion as parallel runs with two short connectors.
        rawpatch=np.array([[float(F(v)) for v in p] for p in data['patches'][which]['points']])
        pp=rawpatch@matrix
        ts=(rawpatch[:,2]-rawpatch[0,2])/(rawpatch[-1,2]-rawpatch[0,2])
        axis=(1-ts[:,None])*points[-1]+ts[:,None]*points[0]
        delta=pp-axis
        d=np.array(base[-1])-np.array(base[-2]);length=np.linalg.norm(d)
        normal=np.array([-d[1],d[0]])/length
        transverse=delta[:,:2]@normal
        area=sum(transverse[i]*delta[i+1,2]-transverse[i+1]*delta[i,2] for i in range(len(delta)-1))
        hand=1 if area>=0 else -1
        marked='meridian_marking' in data
        if marked:
            # Signed profiles use the orientation of the radial (x,y) plane,
            # rather than the net winding, which can cancel the added turn.
            orientation=(normal@matrix[0,:2])*matrix[1,2]-(normal@matrix[1,:2])*matrix[0,2]
            hand=1 if orientation>=0 else -1
        side=signs[-1]
        pa,pb=np.array(copy[-2]),np.array(copy[-1])
        za,zb=zcopy[-2],zcopy[-1]
        new=[];nz=[]
        half_span=min(width/length,.12/max(1,abs(turns)))
        if marked:
            half_span=min(width/length,.12/max(1,abs(int(data['meridian_marking']['base_turns']))))
            profile,patch_roles=_closing_profile(data,which,half_span)
        else:
            profile=meridian_steps(abs(turns),half_span)
            patch_roles=[which]*(len(profile)-1)
        for t,off,depth in profile:
            p=(1-t)*pa+t*pb+normal*(off-1)*side*width
            new.append(tuple(p))
            nz.append((1-t)*za+t*zb+hand*side*width*depth)
        copy=copy[:-2]+new;zcopy=zcopy[:-2]+nz
        roles=roles[:-1]+patch_roles
    paths,depths,all_roles=parallel_crossing_transition(
        [base,copy],[zbase,zcopy],edge_roles=[['plat']*(len(base)-1),roles])
    result=(paths[0],paths[1],depths[0],depths[1],width,expansion,matrix)
    return result+(all_roles[1],) if with_roles else result


def save_insertion_still(data,which,path,**options):
    from jonesrec.visualization.box._pipe_stills import save_pipe_still
    return save_pipe_still(data,which,path,**options)
