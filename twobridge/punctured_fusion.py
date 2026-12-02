"""Fusion-tree evaluation of a relative link with two fixed puncture strands.

Close only the moving components. The two puncture objects a,b remain open,
in fusion channel c. An essential fundamental loop around either puncture
or both acts by -(A^(2d+2)+A^(-2d-2)), for d=a,b,c respectively.
Each evaluation is one exact dual pairing, not the full handlebody polynomial.
"""
from fractions import Fraction as F
from math import prod
from mixed_fusion_tree import KL,act,cup,cap
from projection_genericity import compile_generic_events
from geometry_certificate import certified_d2,sub,dot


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
    # The compiler's puncture strands extend across the complete sweep.
    # Cover the complete physical vertex homotopy, not only the unit slab.
    heights=[F(v[2]) for curves in (original,physical) for p in curves for v in p]
    low,high=min(heights)-1,max(heights)+1
    obstacles=[((F(x),F(1),low),(F(x),F(1),high)) for x in (1,5)]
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
            if certified_d2(a,b,c,d)<=threshold:raise ValueError('joint perturbation separation not certified')
            tested+=1
    for p in original:
        for i,v in enumerate(p):
            u,w=sub(p[i-1],v),sub(p[(i+1)%len(p)],v)
            error=4*bound*(sum(abs(c) for c in u)+sum(abs(c) for c in w))+16*bound**2
            cross=(u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0])
            if min(dot(u,u),dot(w,w))<=16*bound**2 or not(dot(u,w)<-error or dot(cross,cross)>error**2):
                raise ValueError('adjacent-edge perturbation not certified')
    return {'displacement_L1_bound':str(bound),'close_pairs_checked':tested,'certified':True}


def certify_block_straightening(coords,horizontal_shear):
    """Return the contiguous enclosed block; reject any swept-boundary contact.

    At a fixed y, inverse straightening interpolates linearly between
    x-horizontal_shear*(y-1) and x. Horizontal boundary contacts must be
    checked too: strict inside tests alone do not detect them.
    """
    lower,upper=F(1,4),F(23,4)
    bottom,top=F(1,4),F(7,4)
    selected=[i for i,(xx,yy) in enumerate(coords)
              if bottom<yy<top and lower<xx-horizontal_shear*(yy-1)<upper]
    straight=[i for i,(xx,yy) in enumerate(coords)
              if bottom<yy<top and lower<xx<upper]
    if not selected or selected!=straight or selected!=list(range(min(selected),max(selected)+1)):
        raise ValueError('core loop is not a certified contiguous block')
    for i,(xx,yy) in enumerate(coords):
        before=xx-horizontal_shear*(yy-1)
        same_outside_side=max(xx,before)<lower or min(xx,before)>upper
        if yy in (bottom,top) and not same_outside_side:
            raise ValueError('straightening would cross a strand on a horizontal loop edge')
        if bottom<yy<top and i not in selected and not same_outside_side:
            raise ValueError('straightening would cross a strand')
    return selected


def compile_morse(curves,height_shear=F(0),certify=True,horizontal_shear=F(0),height_y_shear=F(0),loop_slice=None,cut_height=None,side_tangent=None,expected_disk_strands=2,include_event_heights=False):
    """Exact rational Morse diagram in projection (x,z), with y as depth.

    side_tangent selects an orthogonal side-view camera rotated about z.
    It is exclusive with the legacy shear options. The gamma marker then
    certifies the physical disk piercings in this camera's projected order.

    Perturbations depend on vertex coordinates, preserving common geometry
    between separately compiled closures. Genericity is checked afterwards.
    """
    if not curves or any(len(curve)<3 for curve in curves):
        raise ValueError('projection requires nonempty closed polygons with at least three vertices')
    from vertex_perturbation import sweep_vertex
    eps=F(1,10**17)
    if side_tangent is not None:
        tangent = F(side_tangent)
        if not tangent or height_shear or horizontal_shear or height_y_shear:
            raise ValueError('side_tangent must be nonzero and cannot be combined with shears')
        physical = [[sweep_vertex(point) for point in curve] for curve in curves]
        certificate = certify_perturbation(curves, physical, F(0)) if certify else {'certified': False}
        N = 1/tangent
        # Orthogonal camera axes (1,-N,0), (N,1,0), (0,0,1).
        # Both horizontal axes have length sqrt(1+N^2). Omitting their
        # common positive normalization keeps all calculations rational.
        points = [[(x-N*(y-1), N*x+y-1, z) for x,y,z in curve] for curve in physical]
        punctures = [(F(x), N*x) for x in (1,5)]
    else:
        points=[[sweep_vertex(point, height_shear, horizontal_shear, height_y_shear)
                 for point in curve] for curve in curves]
        certificate=certify_perturbation(curves,points,height_shear,horizontal_shear,height_y_shear) if certify else {'certified':False}
        punctures = None
    segments,events,genericity = (compile_generic_events(points) if punctures is None
                                  else compile_generic_events(points, punctures=punctures))
    def coordinates(edge,z):
        a,b=segments[edge];r=(z-a[2])/(b[2]-a[2])
        return a[0]+r*(b[0]-a[0]),a[1]+r*(b[1]-a[1])
    if loop_slice is not None:
        if height_shear or height_y_shear:raise ValueError('loop slice requires unchanged physical height')
        events.append((F(loop_slice),'block_loop',None,None,None))
    if cut_height is not None:
        cut_height = F(cut_height)
        if not min(ev[0] for ev in events) < cut_height < max(ev[0] for ev in events):
            raise ValueError('The cut is outside the sweep of this closure.')
        events.append((cut_height, 'cut', None, None, None))
    events.sort(key=lambda event:event[0])
    if len({event[0] for event in events})!=len(events):raise ValueError('coincident Morse events')
    active=[(-1,0),(-2,0)];instructions=[];writhes=[0]*len(points);peak=2;loop_certificate=None
    event_heights = []
    for n,event in enumerate(events):
        z,kind,e,f,data=event
        if include_event_heights and kind not in ('cut', 'vertex'):
            event_heights.append(str(z))
        if kind == 'cut':
            cut = {'height': str(z), 'index': len(instructions),
                   'colors': ['a' if edge[0] < 0 else 1 for edge in active]}
        elif kind=='block_loop':
            coords=[coordinates(edge,z) for edge in active]
            if side_tangent is None:
                selected=certify_block_straightening(coords,horizontal_shear)
            else:
                physical_coords = [((x+N*y)/(1+N*N), 1+(y-N*x)/(1+N*N)) for x,y in coords]
                if any(x in (F(1,4),F(23,4)) and F(1,4)<=y<=F(7,4) or
                       y in (F(1,4),F(7,4)) and F(1,4)<=x<=F(23,4) for x,y in physical_coords):
                    raise ValueError('a cut strand meets the boundary of the gamma disk')
                selected = [i for i,(x,y) in enumerate(physical_coords)
                            if F(1,4)<x<F(23,4) and F(1,4)<y<F(7,4)]
                if not selected or selected != list(range(min(selected),max(selected)+1)):
                    raise ValueError('disk piercings are not consecutive in the side view')
                piercings = [active[i] for i in selected]
                if len(piercings) != expected_disk_strands or not {(-1,0),(-2,0)}.issubset(piercings):
                    raise ValueError('gamma disk has the wrong punctures or strand count')
            instructions.append(['block_loop',min(selected),len(selected)])
            loop_certificate={'slice':str(z),'contiguous_indices':selected,
                              'slice_points':[[str(xx),str(yy)] for xx,yy in coords],
                              'linear_straightening_avoids_every_strand':True,
                              'pierced_edges':[active[i] for i in selected], 'certified':True} if side_tangent is None else {
                                  'slice':str(z), 'contiguous_indices':selected,
                                  'physical_slice_points':[[str(x),str(y)] for x,y in physical_coords],
                                  'disk_bounds':['1/4','23/4','1/4','7/4'],
                                  'puncture_strands':[0,1], 'pierced_edges':piercings, 'certified':True}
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
            'geometric_perturbation_certified':certificate['certified'],
            'projection_genericity_certificate':genericity,
            'geometric_projection_certified':genericity['certified']}
    if side_tangent is not None:
        result['projection'] = {'kind':'rotated-side', 'rotation_tangent':str(tangent),
            'screen_axis':['1',str(-N),'0'], 'depth_axis':[str(N),'1','0'],
            'vertical_axis':['0','0','1'], 'axis_norm_squared':str(1+N*N)}
    if cut_height is not None:result['cut'] = cut
    if loop_certificate is not None:result['block_loop_certificate']=loop_certificate
    if include_event_heights:result['event_heights']=event_heights
    return result


def evaluate(diagram,colors,a,b,c,store=None,task=None,max_states=None,trace=None):
    """Contract the word; optional FusionTrace records all exact arithmetic.

    A traced run always starts at the first letter, even with a checkpoint.
    The ordinary return value and checkpoint format are unchanged.
    """
    if not KL.admissible(a,b,c):raise ValueError('inadmissible puncture channel')
    boundary=(a,b);vector={(c,):KL.R(1)};start=0;peak=1
    if store is not None and trace is None:
        slots=store.slots(task,'fusion_frontier')
        if slots:
            old=store.get(task,'fusion_frontier',max(map(int,slots)))
            start=old['layer'];boundary=tuple(old['boundary']);vector={tuple(s):KL.R(v) for s,v in old['vector']};peak=old['peak']
    def checkpoint(layer):
        if store is not None:store.put(task,'fusion_frontier',layer,
            {'layer':layer,'boundary':list(boundary),'vector':[[list(s),str(v)] for s,v in sorted(vector.items())],'peak':peak})
    for n,instruction in enumerate(diagram['instructions'][start:],start):
        kind,*args=instruction
        if trace is not None:trace.begin(n+1,instruction,boundary,vector)
        observer=trace.contribution if trace is not None else None
        if kind=='cup':boundary,vector=cup(boundary,vector,args[0],colors[args[1]],observer=observer)
        elif kind=='cap':boundary,vector=cap(boundary,vector,args[0],observer=observer)
        elif kind=='crossing':boundary,vector=act(boundary,vector,*args,observer=observer)
        else:raise ValueError('unsupported Morse instruction: '+str(kind))
        if trace is not None:trace.end(boundary,vector)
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
