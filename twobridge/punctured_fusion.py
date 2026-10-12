"""Fusion-tree evaluation of a relative link with two fixed puncture strands.

Close only the moving components. The two puncture objects a,b remain open,
in fusion channel c. An essential fundamental loop around either puncture
or both acts by -(A^(2d+2)+A^(-2d-2)), for d=a,b,c respectively.
Each evaluation is one exact dual pairing, not the full handlebody polynomial.
"""
from fractions import Fraction as F
from math import prod
from mixed_fusion_tree import KL,act,cup,cap
from skein2disk import seg_intersection
from geometry_certificate import d2,sub,dot


def certify_perturbation(original,perturbed,height_shear,horizontal_shear=F(0),height_y_shear=F(0)):
    """Separation bound for the simultaneous three-dimensional perturbation."""
    physical=[[(x-horizontal_shear*(y-1),y,
                z-height_shear*(x-horizontal_shear*(y-1))-height_y_shear*(y-1))
               for x,y,z in p] for p in perturbed]
    bound=max(sum(abs(F(a)-F(b)) for a,b in zip(v,w))
              for p,pp in zip(original,physical) for v,w in zip(p,pp))
    threshold=4*bound*bound
    segments=[(ci,i,tuple(map(F,p[i])),tuple(map(F,p[(i+1)%len(p)])))
              for ci,p in enumerate(original) for i in range(len(p))]
    obstacles=[((F(x),F(1),F(0)),(F(x),F(1),F(1))) for x in (1,5)]
    tested=0
    for n,(ci,i,a,b) in enumerate(segments):
        candidates=[]
        for cj,j,c,d in segments[:n]:
            if ci==cj and (i-j)%len(original[ci]) in (1,len(original[ci])-1):continue
            candidates.append((c,d))
        candidates+=obstacles
        for c,d in candidates:
            lower=sum(max(F(0),min(a[k],b[k])-max(c[k],d[k]),min(c[k],d[k])-max(a[k],b[k]))**2 for k in range(3))
            if lower>threshold:continue
            if d2(a,b,c,d)<=threshold:raise ValueError('joint perturbation separation not certified')
            tested+=1
    for p in original:
        for i,v in enumerate(p):
            u,w=sub(p[i-1],v),sub(p[(i+1)%len(p)],v)
            error=4*bound*(sum(abs(c) for c in u)+sum(abs(c) for c in w))+16*bound**2
            cross=(u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0])
            if min(dot(u,u),dot(w,w))<=16*bound**2 or not(dot(u,w)<-error or dot(cross,cross)>error**2):
                raise ValueError('adjacent-edge perturbation not certified')
    return {'displacement_L1_bound':str(bound),'close_pairs_checked':tested,'certified':True}


def compile_morse(curves,height_shear=F(0),certify=True,horizontal_shear=F(0),height_y_shear=F(0),loop_slice=None):
    """Exact rational Morse diagram in projection (x,z), with y as height."""
    eps=F(1,10**17);points=[];segments={};events=[];writhes=[];serial=0
    for component,curve in enumerate(curves):
        p=[]
        for i,(x,y,z) in enumerate(curve):
            serial+=1
            p.append((F(x)+horizontal_shear*(F(y)-1)+eps*(17*serial+3),F(y),
                      F(z)+height_shear*F(x)+height_y_shear*(F(y)-1)+eps*serial**2))
        points.append(p)
        for i,a in enumerate(p):segments[component,i]=(a,p[(i+1)%len(p)])
    certificate=certify_perturbation(curves,points,height_shear,horizontal_shear,height_y_shear) if certify else {'certified':False}
    # Fixed colors are assigned by evaluate; these are the two removed arcs.
    low=min(v[2] for p in points for v in p)-1;high=max(v[2] for p in points for v in p)+1
    segments[-1,0]=((F(1),F(1),low),(F(1),F(1),high))
    segments[-2,0]=((F(5),F(1),low),(F(5),F(1),high))
    for component,p in enumerate(points):
        for i,v in enumerate(p):
            before=(component,(i-1)%len(p));after=(component,i)
            if p[i-1][2]>v[2] and p[(i+1)%len(p)][2]>v[2]:kind='cup'
            elif p[i-1][2]<v[2] and p[(i+1)%len(p)][2]<v[2]:kind='cap'
            else:kind='vertex'
            events.append((v[2],kind,before,after,v[0]))
    def coordinates(edge,z):
        a,b=segments[edge];r=(z-a[2])/(b[2]-a[2])
        return a[0]+r*(b[0]-a[0]),a[1]+r*(b[1]-a[1])
    keys=list(segments)
    for n,e in enumerate(keys):
        a,b=segments[e]
        for f in keys[n+1:]:
            c,d=segments[f]
            if e[0]==f[0] and e[0]>=0 and (e[1]-f[1])%len(points[e[0]]) in (0,1,len(points[e[0]])-1):continue
            lo=max(min(a[2],b[2]),min(c[2],d[2]));hi=min(max(a[2],b[2]),max(c[2],d[2]))
            if lo>=hi:continue
            cross=seg_intersection((a[0],a[2]),(b[0],b[2]),(c[0],c[2]),(d[0],d[2]))
            if cross is None or not lo<cross[1]<hi:continue
            z=cross[1];xe,ye=coordinates(e,z);xf,yf=coordinates(f,z)
            if ye==yf:raise ValueError('non-generic overcrossing')
            events.append((z,'crossing',e,f,e if ye>yf else f))
    if loop_slice is not None:
        if height_shear or height_y_shear:raise ValueError('loop slice requires unchanged physical height')
        events.append((F(loop_slice),'block_loop',None,None,None))
    events.sort(key=lambda event:event[0])
    if len({event[0] for event in events})!=len(events):raise ValueError('coincident Morse events')
    active=[(-1,0),(-2,0)];instructions=[];writhes=[0]*len(points);peak=2;loop_certificate=None
    for n,event in enumerate(events):
        z,kind,e,f,data=event
        if kind=='block_loop':
            coords=[coordinates(edge,z) for edge in active]
            selected=[i for i,(xx,yy) in enumerate(coords)
                      if F(1,4)<yy<F(7,4) and
                      F(1,4)<xx-horizontal_shear*(yy-1)<F(23,4)]
            straight=[i for i,(xx,yy) in enumerate(coords)
                      if F(1,4)<yy<F(7,4) and F(1,4)<xx<F(23,4)]
            if selected!=straight or selected!=list(range(min(selected),max(selected)+1)):
                raise ValueError('core loop is not a certified contiguous block')
            # Each point remains strictly on the same side of both moving
            # vertical edges during linear straightening of the sheared core.
            for i,(xx,yy) in enumerate(coords):
                if not F(1,4)<yy<F(7,4):continue
                before=xx-horizontal_shear*(yy-1)
                if i not in selected and not (max(xx,before)<F(1,4) or min(xx,before)>F(23,4)):
                    raise ValueError('straightening would cross a strand')
            instructions.append(['block_loop',min(selected),len(selected)])
            loop_certificate={'slice':str(z),'contiguous_indices':selected,
                              'slice_points':[[str(xx),str(yy)] for xx,yy in coords],
                              'linear_straightening_avoids_every_strand':True}
        elif kind=='cup':
            p=sum(coordinates(edge,z)[0]<data for edge in active)
            above=(z+events[n+1][0])/2 if n+1<len(events) else z+1
            pair=sorted((e,f),key=lambda edge:coordinates(edge,above)[0])
            active[p:p]=pair;instructions.append(['cup',p,e[0]])
        elif kind=='cap':
            indices=sorted((active.index(e),active.index(f)))
            if indices[1]!=indices[0]+1:raise ValueError('cap strands not adjacent')
            p=indices[0];del active[p:p+2];instructions.append(['cap',p])
        elif kind=='vertex':
            if e in active:active[active.index(e)]=f
            elif f in active:active[active.index(f)]=e
            else:raise ValueError('missing monotone strand')
        else:
            indices=sorted((active.index(e),active.index(f)))
            if indices[1]!=indices[0]+1:raise ValueError('crossing strands not adjacent')
            p=indices[0];sign=1 if data==active[p] else -1
            instructions.append(['crossing',p+1,sign]);active[p:p+2]=active[p:p+2][::-1]
            if e[0]==f[0] and e[0]>=0:
                direction=lambda edge:1 if segments[edge][1][2]>segments[edge][0][2] else -1
                writhes[e[0]]+=sign*direction(e)*direction(f)
        peak=max(peak,len(active))
    if active!=[(-1,0),(-2,0)]:raise ValueError('puncture endpoints permuted')
    result={'instructions':instructions,'writhes':writhes,'peak_objects':peak,
            'perturbation':str(eps),'height_shear':str(height_shear),
            'horizontal_shear':str(horizontal_shear),'height_y_shear':str(height_y_shear),'perturbation_certificate':certificate,
            'geometric_perturbation_certified':certificate['certified']}
    if loop_certificate is not None:result['block_loop_certificate']=loop_certificate
    return result


def evaluate(diagram,colors,a,b,c,store=None,task=None,max_states=None):
    if not KL.admissible(a,b,c):raise ValueError('inadmissible puncture channel')
    boundary=(a,b);vector={(c,):KL.R(1)};start=0;peak=1
    if store is not None:
        slots=store.slots(task,'fusion_frontier')
        if slots:
            old=store.get(task,'fusion_frontier',max(map(int,slots)))
            start=old['layer'];boundary=tuple(old['boundary']);vector={tuple(s):KL.R(v) for s,v in old['vector']};peak=old['peak']
    def checkpoint(layer):
        if store is not None:store.put(task,'fusion_frontier',layer,
            {'layer':layer,'boundary':list(boundary),'vector':[[list(s),str(v)] for s,v in sorted(vector.items())],'peak':peak})
    for n,instruction in enumerate(diagram['instructions'][start:],start):
        kind,*args=instruction
        if kind=='cup':boundary,vector=cup(boundary,vector,args[0],colors[args[1]])
        elif kind=='cap':boundary,vector=cap(boundary,vector,args[0])
        else:boundary,vector=act(boundary,vector,*args)
        peak=max(peak,len(vector))
        if max_states is not None and len(vector)>max_states:
            checkpoint(n+1)
            raise RuntimeError('fusion state guard reached'+('; full frontier saved' if store is not None else '; no checkpoint store supplied'))
        if (n+1)%20==0:checkpoint(n+1)
    if boundary!=(a,b) or set(vector)-{(c,)}:raise ValueError('invalid relative closure')
    checkpoint(len(diagram['instructions']))
    value=vector.get((c,),KL.R(0))
    return value,{'peak_fusion_states':peak,'peak_objects':diagram['peak_objects'],
                  'individual_TL_matchings_generated':False,'full_handlebody_polynomial':False,
                  'geometric_perturbation_certified':diagram['geometric_perturbation_certified']}
