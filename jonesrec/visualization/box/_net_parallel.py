"""Clearance-controlled offsets of the unfolded production strands."""
from fractions import Fraction as F
from math import hypot
from jonesrec.visualization.box._box_net import flatten
from jonesrec.visualization.box._box_diagrams import face
from jonesrec.visualization.box._parallel_layout import parallel,clearance,sub,parallel_crossing_transition


def make_layout(data,which):
    core=[tuple(map(F,p)) for p in data['curves']['plat']]
    radial=[tuple(map(F,p)) for p in data['curves']['U'][:len(core)]]
    trails=[];signs=[];ids=[]
    for i,(a,b) in enumerate(zip(core,core[1:]+core[:1])):
        name=face(a,b)
        if a[0]==b[0] and a[0] in (1,5) and a[1]==b[1] and a[2]!=b[2]:
            name='Left end' if a[0]==1 else 'Right end'
        if name is None:raise ValueError('A strand has no face in the box net.')
        p,q=tuple(map(float,flatten(name,a))),tuple(map(float,flatten(name,b)))
        r,t=flatten(name,radial[i]),flatten(name,radial[(i+1)%len(core)])
        d=sub(q,p);normal=(-d[1],d[0]);delta=((float(r[0]+t[0])-p[0]-q[0])/2,(float(r[1]+t[1])-p[1]-q[1])/2)
        orient=1 if sum(x*y for x,y in zip(delta,normal))>=0 else -1
        if trails and trails[-1][-1]==p:
            trails[-1].append(q);signs[-1].append(orient);ids[-1].append(i)
        else:trails.append([p,q]);signs.append([orient]);ids.append([i])
    baseline=clearance(trails);width=baseline/3
    copies=[parallel(p,[width*s for s in ss]) for p,ss in zip(trails,signs)]
    depths=[[0.]*len(p) for p in trails]
    # The radial collar is inside each unfolded face, so it passes under
    # a surface strand. Tangential offset sign does not determine depth.
    copydepths=[[-width]*len(p) for p in copies]
    remaining=clearance(trails+copies)
    turns=int(data['patches'][which]['turns'])
    from jonesrec.visualization.box._box_stills import _closing_profile
    base_role = which
    copy_roles = [[base_role]*(len(path)-1) for path in copies]
    if turns or 'meridian_marking' in data:
        # Retain all framing-correction turns in the production patch.
        for k,ii in enumerate(ids):
            if len(core)-1 not in ii:continue
            j=ii.index(len(core)-1);a,b=trails[k][j:j+2];p,q=copies[k][j:j+2]
            dx,dy=sub(b,a);length=hypot(dx,dy);normal=(-dy/length,dx/length)
            ss=signs[k][j];wave=[];z=[]
            # Parallel runs alternate sides only at the two short connectors.
            profile, roles = _closing_profile(data,which,width/length)
            for t,side,depth in profile:
                center=(a[0]+t*dx,a[1]+t*dy)
                off=ss*width*side
                wave.append((center[0]+off*normal[0],center[1]+off*normal[1]))
                z.append(ss*width*depth+1e-7)
            wave[0]=p;wave[-1]=q
            copies[k]=copies[k][:j]+wave+copies[k][j+2:]
            copy_roles[k][j:j+1]=['meridian' if role=='meridian' else base_role for role in roles]
            copydepths[k]=copydepths[k][:j]+z+copydepths[k][j+2:]
    # Every original reflected arc gets the same reflected insertion.
    mirrors=[];mirrorcopies=[]
    for k,ii in enumerate(ids):
        for j,i in enumerate(ii):
            a,b=core[i],core[(i+1)%len(core)]
            if a[2]!=1 or b[2]!=1:continue
            if max(a[0],b[0])<=1:h=1.
            elif min(a[0],b[0])>=5:h=7.
            else:continue
            mirrors.append([(2*h-p[0],p[1]) for p in trails[k][j:j+2]])
            mirrorcopies.append([(2*h-p[0],p[1]) for p in copies[k][j:j+2]])
    edge_roles = [['plat']*(len(path)-1) for path in trails] + copy_roles
    allpaths,zall,roles=parallel_crossing_transition(trails+copies,depths+copydepths,edge_roles=edge_roles)
    # The meridional crossing itself is intentional and represented by gaps.
    expansion=max(2.,1.1*baseline/remaining)
    return {'edge_roles':roles,'copy_role':base_role,'paths':allpaths,'depths':zall,'count':len(trails),
            'mirrors':mirrors,'mirrorcopies':mirrorcopies,
            'baseline':baseline,'clearance':remaining,'expansion':expansion,'width':width}
