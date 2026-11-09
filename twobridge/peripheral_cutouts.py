"""One common peripheral tangle, a local meridian, and a crossing-free gamma slot."""
from copy import deepcopy
from fractions import Fraction as F
from production_geometry import freeze
from punctured_fusion import compile_morse
from fusion_certification import runtime_design
from u_support import writhe
from le_geometry import as_curve


def _radial_distance2(a,b,center=(F(1),F(1))):
    u=(a[0]-center[0],a[1]-center[1]);v=(b[0]-a[0],b[1]-a[1])
    vv=sum(c*c for c in v)
    s=max(F(0),min(F(1),-sum(x*y for x,y in zip(u,v))/vv)) if vv else F(0)
    return sum((x+s*y)**2 for x,y in zip(u,v))


def curves(geometry,meridian_window=(F(3,10),F(21,50))):
    """Move turns along the empty closing-strand cylinder, keeping endpoints.

    Both words use all U turns in a common lower interval. V inserts one
    additional positive meridional turn in the indicated interval; U has
    a straight segment there. The gamma slice remains at height 1/2.
    """
    c=geometry.u_certificate['construction'];base=list(freeze(c['radial_boundary']))
    bottom,top=base[-1],base[0];radius=F(c['radius']);z0,z1=bottom[2],top[2]
    if radius<=0 or not z0<F(1,10)<F(11,50)<meridian_window[0]<meridian_window[1]<F(1,2)<z1:
        raise ValueError('Invalid meridian window or closing cylinder.')
    clearance=[]
    for i,(a,b) in enumerate(zip(base,base[1:])):
        # Horizontal cap faces may meet the cylinder at its boundary ends.
        if a[2]==b[2] and a[2] in (z0,z1):continue
        dist=_radial_distance2(a,b)
        if dist<=radius**2:raise ValueError('The closing cylinder meets another strand.')
        clearance.append((i,str(dist)))
    def point(z,k=0):
        xy=((radius,F(0)),(F(0),radius),(-radius,F(0)),(F(0),-radius))[k%4]
        return (1+xy[0],1+xy[1],z)
    def turns(n,lo,hi):
        if not n:return [point(lo),point(hi)]
        return [point(lo+(hi-lo)*F(k,4*abs(n)),k if n>0 else -k)
                for k in range(4*abs(n)+1)]
    n=-int(geometry.u_certificate['initial_linking'])
    common=base+turns(n,F(1,10),F(11,50))
    a,b=meridian_window
    u=common+[point(a),point(b)]
    v=common+turns(1,a,b)
    return {'U':u,'V':v}, {'schema':'closing-cylinder-cutouts-v1','radius':str(radius),
        'axis':[1,1],'common_turns':n,'meridian_turns':1,
        'meridian_window':[str(a),str(b)],'gamma_slice':'1/2',
        'radial_clearance_squared':clearance}


def compile_family(geometry,*,horizontal_shear=None,side_tangent=None):
    polys,witness=curves(geometry);designs={}
    for side in ('U','V'):
        if side_tangent is None and horizontal_shear is None:
            horizontal_shear=F(10)
        diagram=compile_morse([polys[side]],horizontal_shear=horizontal_shear or 0,
                              side_tangent=side_tangent,expected_disk_strands=4,loop_slice=F(1,2))
        ref=writhe(as_curve(geometry.polygon(side)))
        designs[side]={'diagram':diagram,'framing':ref-diagram['writhes'][0],
                       'surface_writhe':ref,'maximum_power':(geometry.p+1)//2-1}
    design=runtime_design({'rank':(geometry.p+1)//2,'presentation':[geometry.p,geometry.m],'designs':designs})
    u,v=[design['designs'][s]['diagram']['instructions'] for s in ('U','V')]
    prefix=0
    while prefix<min(len(u),len(v)) and u[prefix]==v[prefix]:prefix+=1
    suffix=0
    while suffix<min(len(u),len(v))-prefix and u[-suffix-1]==v[-suffix-1]:suffix+=1
    mu=u[prefix:len(u)-suffix];mv=v[prefix:len(v)-suffix]
    if mu or len(mv)!=2 or any(e[0]!='crossing' for e in mv):
        raise ValueError('The local meridian did not compile to one isolated full twist.')
    if mv[0]!=mv[1]:raise ValueError('The meridian crossings must be a full twist on the same pair.')
    cut=next(i for i,e in enumerate(u) if e[0]=='block_loop')
    if prefix>cut:raise ValueError('The meridian is not left of the gamma slot.')
    witness.update(common_prefix=u[:prefix],meridian=mv,
                   common_middle=u[prefix:cut],gamma=u[cut],common_right=u[cut+1:])
    design['cutouts']=witness
    return design


def enhance_family(geometry,*,max_states=3113,max_extra_crossings=2,pickup=True):
    """Simplify the shared pieces, with meridian and gamma boundaries fixed."""
    design=simplify_family(compile_family(geometry),max_states=max_states,
                           max_extra_crossings=max_extra_crossings,pickup=pickup)
    baseline=runtime_design(geometry.compile_sources())
    for side in ('left','right'):design['designs'][side]=baseline['designs'][side]
    return design


def simplify_family(design,*,max_states=3113,max_extra_crossings=2,pickup=True):
    """Simplify a selected longitude presentation relative to both insertion slots."""
    from tangle_words import simplify,graph
    source=design;design=deepcopy(source)
    cutouts=design['cutouts'];u=design['designs']['U']['diagram']['instructions']
    cut=next(i for i,e in enumerate(u) if e[0]=='block_loop')
    ambient=[e for e in u if e[0]!='block_loop']
    left_end=len(cutouts['common_prefix'])
    segments=[('left',0,left_end),('middle',left_end,cut),('right',cut,len(ambient))]
    results={}
    for name,start,stop in segments:
        results[name]=simplify(ambient,start,stop,max_states=max_states,
                              max_extra_crossings=max_extra_crossings,pickup=pickup)
    left=results['left']['instructions'];middle=results['middle']['instructions'];right=results['right']['instructions']
    marker=cutouts['gamma'];mu=cutouts['meridian'];shift=sum(r['framing_shift'] for r in results.values())
    for side in ('U','V'):
        entry=design['designs'][side];original=deepcopy(entry['diagram'])
        instructions=left+(mu if side=='V' else [])+middle+[marker]+right
        stripped=[e for e in instructions if e[0]!='block_loop']
        if graph(stripped)['output_colors']!=['a','a']:raise ValueError('Enhanced family does not close.')
        entry['diagram']={'instructions':instructions,'writhes':[original['writhes'][0]-shift],
                          'source_diagram':original,'relative_simplification_verified':True}
        entry['framing']+=shift
    design['cutouts'].update(common_prefix=left,common_middle=middle,common_right=right,
                              simplification=results,framing_shift=shift,
                              source_words={s:source['designs'][s]['diagram']['instructions'] for s in ('U','V')})
    import hashlib
    from pathlib import Path
    root=Path(__file__).resolve().parent
    implementation={n:hashlib.sha256((root/n).read_bytes()).hexdigest() for n in
                    ('peripheral_cutouts.py','tangle_words.py','relative_tangle.py','marked_pickup.py')}
    design['family_enhancement']={'implementation':implementation,'schema':'relative-peripheral-family-v1','max_states':max_states,
        'max_extra_crossings':max_extra_crossings,'pickup':pickup,
        'boundary_verified':True,'word_roundtrip_verified':True}
    return design


def cached_family(geometry,*,max_states=3113,max_extra_crossings=2,pickup=True):
    """Source-bound cache shared by production and notebook diagrams."""
    from pathlib import Path
    import hashlib,json
    from jonesrec._cache import ArtifactCache
    options={'max_states':max_states,'max_extra_crossings':max_extra_crossings,'pickup':pickup}
    root=Path(__file__).resolve().parents[1]
    names=['peripheral_cutouts.py','tangle_words.py','relative_tangle.py','marked_pickup.py',
           'production_geometry.py','punctured_fusion.py','le_geometry.py']
    binding={'schema':'relative-peripheral-family-v1','presentation':[geometry.p,geometry.m],
             'options':options,'sources':{n:hashlib.sha256((root/'twobridge'/n).read_bytes()).hexdigest() for n in names}}
    return ArtifactCache(root/'out/jonesrec_ops.sqlite').compute('PERIPHERAL_FAMILY',binding,
        lambda:json.loads(json.dumps(enhance_family(geometry,**options),default=str)))
