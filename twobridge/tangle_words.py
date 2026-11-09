"""Boundary-preserving conversion between typed Morse words and crossing graphs.

Artificial curls mark boundary ports in the closed graph used by the existing
relative simplifier. They remain fixed and are never part of the returned word.
Puncture strands are protected from the fundamental-colour R-I rule.
"""
from copy import deepcopy
import graph_bracket as G
import relative_tangle as R


class Wires:
    def __init__(self):
        self.parent={};self.colors={};self.origins={};self.serial=0
    def new(self,color,origin=-1):
        x=('w',self.serial);self.serial+=1;self.parent[x]=x;self.colors[x]=color;self.origins[x]={origin};return x
    def find(self,x):
        if self.parent[x]!=x:self.parent[x]=self.find(self.parent[x])
        return self.parent[x]
    def join(self,a,b):
        a,b=self.find(a),self.find(b)
        if self.colors[a]!=self.colors[b]:raise ValueError('A wire joins different colours.')
        self.parent[b]=a;self.origins[a].update(self.origins[b])


def graph(events, input_colors=('a','a')):
    """An exact open graph; ports B/T retain their order, X has CCW ports."""
    w=Wires();ports={};roles={};active=[];crossings=[];marks={};next_v=0
    def attach(port,wire,color):ports[port]=wire;roles[port]=color
    for i,color in enumerate(input_colors):
        wire=w.new(color);active.append(wire);attach(('B',i),wire,color)
    for number,event in enumerate(events):
        kind=event[0]
        if kind=='cup':
            p=event[1];color=event[2] if len(event)>2 else '1'
            if not 0<=p<=len(active):raise ValueError('Invalid cup position.')
            a,b=w.new(color,number),w.new(color,number);w.join(a,b);active[p:p]=[a,b]
        elif kind=='cap':
            p=event[1]
            if not 0<=p<len(active)-1:raise ValueError('Invalid cap position.')
            w.join(*active[p:p+2]);del active[p:p+2]
        elif kind=='crossing':
            p,sign=event[1]-1,event[2]
            if sign not in (-1,1) or not 0<=p<len(active)-1:raise ValueError('Invalid crossing.')
            v=next_v;next_v+=1;crossings.append((number,v))
            r=1 if sign==1 else 0
            bottom=[r,(r+1)%4];top=[(r-1)%4,(r-2)%4]
            a,b=active[p:p+2];ca,cb=w.colors[w.find(a)],w.colors[w.find(b)]
            attach(('X',v,bottom[0]),a,ca);attach(('X',v,bottom[1]),b,cb)
            na,nb=w.new(cb),w.new(ca)
            attach(('X',v,top[0]),na,cb);attach(('X',v,top[1]),nb,ca)
            active[p:p+2]=[na,nb]
        elif kind=='mark':
            values=[]
            for i,a in enumerate(active):
                color=w.colors[w.find(a)];v=next_v;next_v+=1
                attach(('X',v,0),a,color)
                loop=w.new(color);attach(('X',v,1),loop,color);attach(('X',v,2),loop,color)
                b=w.new(color);attach(('X',v,3),b,color);active[i]=b
                values.append(v)
            marks[event[1]]=values
        else:raise ValueError('Unknown typed Morse instruction: '+kind)
    for i,a in enumerate(active):attach(('T',i),a,w.colors[w.find(a)])
    groups={}
    for port,a in ports.items():groups.setdefault(w.find(a),[]).append(port)
    all_roots={w.find(a) for a in w.parent};loop_roots=sorted(all_roots-set(groups));loops=[w.colors[a] for a in loop_roots]
    edges={}
    for group in groups.values():
        if len(group)!=2:raise ValueError('Incomplete Morse wire.')
        a,b=group;edges[a]=b;edges[b]=a
    return {'edges':edges,'roles':roles,'loops':loops,'crossings':crossings,'marks':marks,
            'output_colors':[w.colors[w.find(a)] for a in active],
            'loop_origins':[sorted(w.origins[a]) for a in loop_roots]}


def marked_graph(word,start,stop):
    events=word[:start]+[['mark','bottom']]+word[start:stop]+[['mark','top']]+word[stop:]
    d=graph(events)
    if d['output_colors']!=['a','a']:raise ValueError('A production word must end at the two punctures.')
    e=dict(d['edges']);roles=d['roles']
    # Close the two exterior puncture strands by caps. This closure is fixed.
    for side in ('B','T'):
        a,b=(side,0),(side,1);x,y=e[a],e[b]
        del e[a];del e[b];e[x]=y;e[y]=x
    ee={(a[1],a[2]):((b[1],b[2]),(0,0)) for a,b in e.items()}
    rr={(a[1],a[2]):roles[a] for a in e}
    vertices=sorted({a[0] for a in ee})
    spec={'edges':[[v,h,u,k,*z] for (v,h),((u,k),z) in sorted(ee.items())],
          'order':vertices,'factor':[[0,0,0,0,1]],'loops':[[0,0] for _ in d['loops']],
          'loop_roles':d['loops'],'simplify_roles':['1'],'component_roles':[[v,h,rr[v,h]] for v,h in sorted(rr)]}
    R._validate(spec)
    inside=[v for number,v in d['crossings'] if start<number<stop+1]
    # The opening mark occupies index start; source interval starts at start+1.
    bottom=[(v,3) for v in d['marks']['bottom']];top=[(v,0) for v in d['marks']['top']]
    movable=list(inside)
    spec['interior_loop_indices']=[i for i,origins in enumerate(d['loop_origins']) if any(start<n<stop+1 for n in origins)]
    return spec,inside,movable,bottom,top


def _normalise(edges,active,top,events):
    active=list(active);events=list(events)
    while True:
        pair=next((p for p in range(len(active)-1)
                   if edges[active[p]][0]==active[p+1]),None)
        if pair is None:break
        events.append(['cap',pair]);del active[pair:pair+2]
    return tuple(active),events


def to_word(spec,inside,bottom,top,input_colors,*,max_states=20000):
    """Peel a planar open graph into cups, crossings and caps.

    The round-trip below checks every surviving crossing and boundary wire;
    successful output is not inferred from a numerical skein comparison.
    """
    edges={(v,h):((u,k),(a,b)) for v,h,u,k,a,b in spec['edges']}
    roles={(v,h):role for v,h,role in spec['component_roles']}
    top_lookup={h:i for i,h in enumerate(top)};inside=set(inside)
    initial=tuple(bottom);seen=set();stack=[(initial,frozenset(inside),[],[])]
    while stack:
        active,remaining,events,mapping=stack.pop()
        active,events=_normalise(edges,active,top,events)
        key=(active,remaining)
        if key in seen:continue
        seen.add(key)
        if len(seen)>max_states:raise ValueError('Open Morse extraction exhausted its state budget.')
        targets=[edges[h][0] for h in active]
        if not remaining:
            # At this point any missing top endpoints are crossing-free cups.
            if any(h not in top_lookup for h in targets):continue
            positions=[top_lookup[h] for h in targets]
            if positions!=sorted(positions):continue
            while len(targets)<len(top):
                missing=[i for i,h in enumerate(top) if h not in targets]
                found=False
                for i in missing:
                    dest=edges[top[i]][0]
                    if dest not in top_lookup:continue
                    j=top_lookup[dest]
                    if j<=i or any(i<k<j for k in positions):continue
                    if any(i<k<j for k in missing):continue
                    p=sum(k<i for k in positions)
                    if roles[top[i]]!='1':continue
                    events.append(['cup',p]);targets[p:p]=[top[i],top[j]];positions[p:p]=[i,j];found=True;break
                if not found:break
            if targets==top:
                extra=spec.get('loop_roles',[])
                if any(c!='1' for c in extra):raise ValueError('A generic-colour closed component cannot be lowered to a fundamental loop.')
                events=[e for _ in extra for e in (['cup',0],['cap',0])]+events
                verify_word(spec,inside,bottom,top,input_colors,events,mapping)
                return events
            continue
        choices=[]
        for v in remaining:
            indices=[i for i,h in enumerate(targets) if h[0]==v]
            k=len(indices)
            if not k:continue
            p=indices[0]
            if indices!=list(range(p,p+k)):continue
            incoming=[targets[i][1] for i in indices];r=incoming[0]
            if incoming!=[(r+j)%4 for j in range(k)]:continue
            if k==1 and roles[v,(r+1)%4]!='1':continue
            if k==3 and roles[v,r]!='1':continue
            if k==4 and any(roles[v,h]!='1' for h in range(4)):continue
            out=[(v,(r-j-1)%4) for j in range(4-k)]
            sign=1 if r%2 else -1
            local=([['cup',p+1],['crossing',p+1,sign]] if k==1 else
                   [['crossing',p+1,sign]] if k==2 else
                   [['crossing',p+1,sign],['cap',p+1]] if k==3 else
                   [['crossing',p+2,-sign],['cap',p],['cap',p]])
            # A complete incoming star uses a different virtual bottom pair.
            rotation=(r-(1 if sign==1 else 0))%4 if k<4 else (r+1-(1 if -sign==1 else 0))%4
            choices.append((-(k),v,tuple(active[:p])+tuple(out)+tuple(active[p+k:]),
                            remaining-{v},events+local,mapping+[(v,rotation)]))
        if not choices:
            # An unlinked closed component can start with two cups.
            for v in sorted(remaining):
                if any(roles[v,h]!='1' for h in range(4)):continue
                r=0;out=[(v,3),(v,2),(v,1),(v,0)]
                choices.append((0,v,tuple(out)+active,remaining-{v},
                    events+[['cup',0],['cup',1],['crossing',1,-1]],mapping+[(v,0)]))
        for _,v,new,rest,ev,mp in sorted(choices,reverse=True):stack.append((new,frozenset(rest),ev,mp))
    raise ValueError('No typed Morse exhaustion found for this boundary.')


def verify_word(spec,inside,bottom,top,input_colors,word,mapping):
    d=graph(word,input_colors);edges={(v,h):(u,k) for v,h,u,k,a,b in spec['edges']}
    b={h:('B',i) for i,h in enumerate(bottom)};t={h:('T',i) for i,h in enumerate(top)}
    crossing_map={v:(old,rot) for (_,v),(old,rot) in zip(d['crossings'],mapping)}
    def convert(port):
        if port[0]!='X':return port
        old,rot=crossing_map[port[1]]
        if rot%2:raise ValueError('Morse output changes the overpassing strand.')
        return ('X',old,(port[2]+rot)%4)
    actual={convert(a):convert(z) for a,z in d['edges'].items()}
    def label(h):
        if h in b:return b[h]
        if h in t:return t[h]
        if h[0] in inside:return ('X',h[0],h[1])
        raise ValueError('An open tangle escaped its marked boundary.')
    expected={}
    for h in [*bottom,*top,*[(v,j) for v in inside for j in range(4)]]:
        expected[label(h)]=label(edges[h])
    roles={(v,h):role for v,h,role in spec['component_roles']}
    expected_roles={label(h):roles[h] for h in [*bottom,*top,*[(v,j) for v in inside for j in range(4)]]}
    actual_roles={convert(h):role for h,role in d['roles'].items()}
    if actual_roles!=expected_roles:raise ValueError('Morse output changes a strand colour.')
    if actual!=expected or len(d['crossings'])!=len(inside):
        raise ValueError('Morse output does not reproduce the marked open graph.')
    return True


def simplify(word,start=0,stop=None,*,max_states=3113,max_extra_crossings=2,pickup=True):
    word=[list(e) for e in word];stop=len(word) if stop is None else stop
    if not 0<=start<=stop<=len(word):raise ValueError('Invalid word interval.')
    if any(e[0]=='block_loop' for e in word[start:stop]):
        raise ValueError('Select a tangle on one side of the fixed gamma cut.')
    a=sum(e[0]!='block_loop' for e in word[:start])
    b=sum(e[0]!='block_loop' for e in word[:stop])
    word=[e for e in word if e[0]!='block_loop'];start,stop=a,b
    spec,inside,movable,bottom,top=marked_graph(word,start,stop)
    result=R.enhance(spec,movable,max_states,max_extra_crossings,pickup)
    out=result['spec'];old_vertices=set(spec['order']);new_vertices=set(out['order'])
    selected=(set(inside)&new_vertices)|(new_vertices-old_vertices)
    before_colors=graph(word[:start])['output_colors']
    local=deepcopy(out)
    keep=spec['interior_loop_indices']+list(range(len(spec['loops']),len(out['loops'])))
    local['loops']=[out['loops'][i] for i in keep]
    local['loop_roles']=[out['loop_roles'][i] for i in keep]
    emitted=to_word(local,selected,bottom,top,before_colors)
    factor=out['factor']
    if len(factor)!=1 or factor[0][1:4]!=[0,0,0] or factor[0][0]%3:
        raise ValueError('Unexpected relative framing factor.')
    # The graph crossing convention is the mirror of the native F/R word.
    # Transport the scalar by t -> t^-1 when lowering back to that word.
    shift=-factor[0][0]//3
    if factor[0][4]!=(-1)**shift:raise ValueError('Relative framing factor is not a ribbon twist.')
    return {'instructions':emitted,'framing_shift':shift,
            'source_instructions':word[start:stop],
            'input_colors':before_colors,'output_colors':graph(word[:stop])['output_colors'],
            'certificate':result['enhancement'],'marked_graph':out,
            'before_crossings':sum(e[0]=='crossing' for e in word[start:stop]),
            'after_crossings':sum(e[0]=='crossing' for e in emitted)}


def simplify_preserving_cut(word, *, max_states=3113, max_extra_crossings=2, pickup=True):
    """Simplify each side of one block_loop, fixing every ordered cut port.

    Numeric third cup fields are compiler component IDs (fundamental color),
    whereas string fields are the typed-word colors accepted by graph().
    The returned framing_shift restores the original word by (-t^3)^shift.
    Each half retains its own relative-move certificate and correction.
    """
    source=deepcopy(list(word))
    cuts=[i for i,e in enumerate(source) if e[0]=='block_loop']
    if len(cuts)!=1:raise ValueError('Expected exactly one block_loop cut.')
    cut=cuts[0];marker=source[cut]
    if len(marker)!=3:raise ValueError('Invalid block_loop marker.')
    typed=[list(e[:2]) if e[0]=='cup' and len(e)==3 and isinstance(e[2],int)
           else list(e) for e in source]
    colors=graph(typed[:cut])['output_colors']
    p,n=marker[1:]
    if not isinstance(p,int) or not isinstance(n,int) or p<0 or n<1 or p+n>len(colors):
        raise ValueError('Insertion block is outside the cut boundary.')
    options=dict(max_states=max_states,max_extra_crossings=max_extra_crossings,pickup=pickup)
    left=simplify(typed,0,cut,**options)
    right=simplify(typed,cut+1,len(typed),**options)
    if left['output_colors']!=colors or right['input_colors']!=colors:
        raise ValueError('Relative simplification changed the cut colors.')
    assembled=left['instructions']+[list(marker)]+right['instructions']
    plain=left['instructions']+right['instructions']
    if graph(plain)['output_colors']!=['a','a']:
        raise ValueError('Simplified word changed the exterior boundary.')
    return dict(instructions=assembled,source_instructions=source,
                framing_shift=left['framing_shift']+right['framing_shift'],
                cut=len(left['instructions']),source_cut=cut,cut_colors=colors,
                block=list(marker[1:]),left=left,right=right,
                before_crossings=left['before_crossings']+right['before_crossings'],
                after_crossings=left['after_crossings']+right['after_crossings'])
