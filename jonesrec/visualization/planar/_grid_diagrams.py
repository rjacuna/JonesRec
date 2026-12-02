"""GridPyM rectangular diagrams, with a colored preferred peripheral copy.

Grid layout, moves and parallel-copy construction are delegated to GridPyM.
The small meridian replacement below occupies one empty grid cell next to an
actual knot edge. Every double point is checked to be a transverse crossing.
"""
import copy
from fractions import Fraction as F
import html
from pathlib import Path

from jonesrec.visualization.planar._diagrams import COLORS,svg_path


def polygons(grid):
    A,B=grid;inverse={x:i for i,x in enumerate(B)};seen=set();result=[]
    for start in range(len(A)):
        if start in seen:continue
        row=start;curve=[]
        while row not in seen:
            seen.add(row);curve.extend([(F(B[row]),F(row)),(F(A[row]),F(row))])
            row=inverse[A[row]]
        result.append(curve)
    return result


def crossings(curves,overrides=None):
    """All contacts must be transverse interiors or the two edges of a corner."""
    edges=[]
    for ci,curve in enumerate(curves):
        for i,(a,b) in enumerate(zip(curve,curve[1:]+curve[:1])):
            if (a[0]==b[0])==(a[1]==b[1]):raise ValueError('A grid edge must be nonzero and axis aligned.')
            edges.append({'a':a,'b':b,'component':ci,'index':i,'vertical':a[0]==b[0]})
    result=[]
    for i,e in enumerate(edges):
        for j,f in enumerate(edges[:i]):
            adjacent=(e['component']==f['component'] and
                      (abs(e['index']-f['index']) in (1,len(curves[e['component']])-1)))
            if adjacent:continue
            if e['vertical']==f['vertical']:
                axis=1 if e['vertical'] else 0;fixed=1-axis
                if e['a'][fixed]==f['a'][fixed] and max(min(e['a'][axis],e['b'][axis]),min(f['a'][axis],f['b'][axis]))<=min(max(e['a'][axis],e['b'][axis]),max(f['a'][axis],f['b'][axis])):
                    raise ValueError('Grid strands overlap or touch.')
                continue
            v,h=(e,f) if e['vertical'] else (f,e)
            point=(v['a'][0],h['a'][1])
            if not (min(v['a'][1],v['b'][1])<=point[1]<=max(v['a'][1],v['b'][1]) and
                    min(h['a'][0],h['b'][0])<=point[0]<=max(h['a'][0],h['b'][0])):continue
            if point in (v['a'],v['b'],h['a'],h['b']):
                raise ValueError('A strand touches a corner instead of crossing straight through.')
            over=i if e['vertical'] else j
            if overrides and point in overrides:
                over=i if e['component']==overrides[point] else j
            under=j if over==i else i
            A,B=edges[over],edges[under]
            dx,dy=A['b'][0]-A['a'][0],A['b'][1]-A['a'][1]
            ex,ey=B['b'][0]-B['a'][0],B['b'][1]-B['a'][1]
            sign=1 if dx*ey-dy*ex>0 else -1
            result.append({'over':over,'under':under,'point':point,'sign':sign,
                           'mixed':e['component']!=f['component']})
    return edges,result


def linking(curves,overrides=None):
    _,events=crossings(curves,overrides)
    twice=sum(e['sign'] for e in events if e['mixed'])
    if twice%2:raise ValueError('Odd mixed crossing sum for closed grid components.')
    return twice//2


def meridian(pair):
    """Add a positive meridian in an empty cell adjacent to a knot segment."""
    knot,parallel=pair
    for k,(a,b) in enumerate(zip(knot,knot[1:]+knot[:1])):
        if a[0]!=b[0]:continue
        for i,(c,d) in enumerate(zip(parallel,parallel[1:]+parallel[:1])):
            if c[0]!=d[0] or abs(c[0]-a[0])!=1:continue
            low=max(min(a[1],b[1]),min(c[1],d[1]));high=min(max(a[1],b[1]),max(c[1],d[1]))
            if high-low<1:continue
            # All original horizontal edges lie on integer rows. Thus the
            # interior of this unit cell contains just the two verticals.
            y0=low+F(1,4);y1=low+F(3,4)
            if c[1]>d[1]:y0,y1=y1,y0
            side=c[0]-a[0];other=a[0]-side/2
            detour=[(c[0],y0),(other,y0),(other,y1),(c[0],y1)]
            changed=parallel[:i+1]+detour+parallel[i+1:]
            first_positive=(-side)*(b[1]-a[1])>0
            overrides={(a[0],y0):1 if first_positive else 0,
                       (a[0],y1):0 if first_positive else 1}
            try:
                before=crossings(pair)[1];after=crossings([knot,changed],overrides)[1]
                if len(after)!=len(before)+2:continue
                if linking([knot,changed],overrides)!=linking(pair)+1:continue
            except ValueError:continue
            return [knot,changed],overrides,{'knot_edge':k,'copy_edge':i,'box':detour}
    raise ValueError('No clear meridian cell was found in the parallel grid.')


def construct(name,*,mirror=False):
    try:import GridPythonModule as G
    except ImportError as exc:
        raise ImportError('Install the diagram extra with sage -pip install -e ".[diagrams]".') from exc
    try:original=G.load_knot(name)
    except Exception as exc:
        raise ValueError('GridPyM has no tabulated grid for '+name+'; use style="production" for the exact PL view.') from exc
    if mirror:original=G.mirror_grid(original)
    # Cyclic moves often remove diagram writhe without adding any vertices.
    candidates=[(G.cyclic_shift(original,horizontal=h,vertical=v),h,v)
                for h in range(len(original[0])) for v in range(len(original[0]))]
    grid,h,v=min(candidates,key=lambda item:(abs(G.writhe(item[0])),G.crossing_number(item[0])))
    moves=[]
    while G.writhe(grid):
        before=G.writhe(grid);step=-1 if before>0 else 1
        options=[]
        for row in range(len(grid[0])):
            for kind in ('XNE','XNW','XSE','XSW','ONE','ONW','OSE','OSW'):
                candidate=G.stabilisation(grid,row=row,kind=kind)
                if G.writhe(candidate)==before+step:options.append((candidate,row,kind))
        if not options:raise ValueError('GridPyM could not supply a framing normalization move.')
        grid,row,kind=min(options,key=lambda item:G.crossing_number(item[0]))
        moves.append({'row':row,'kind':kind})
    parallel_grid=G.parallel_copies(grid,2)
    pair=polygons(parallel_grid)
    if len(pair)!=2 or linking(pair)!=0:raise ValueError('GridPyM parallel did not have the required zero framing.')
    v,overrides,patch=meridian(pair)
    diagrams={'plat':[pair[0]],'U':pair,'V':v};panels={}
    for which,curves in diagrams.items():
        edges,events=crossings(curves,overrides if which=='V' else None)
        panels[which]={'curves':curves,'edges':edges,'crossings':events,
                       'linking':None if which=='plat' else linking(curves,overrides if which=='V' else None)}
    return {'schema':'jonesrec.grid-diagrams.v1','knot':name,'grid':grid,'parallel_grid':parallel_grid,
            'backend':'GridPythonModule 0.1.2','source_grid':original,'mirror':mirror,
            'cyclic_shift':{'horizontal':h,'vertical':v},
            'framing_moves':moves,'panels':panels,'meridian':patch}


class GridDiagrams:
    def __init__(self,data,*,panels=('plat','U','V'),context=True,colors=None):
        self._data=copy.deepcopy(data);self.panels=panels;self.context=context
        from jonesrec.visualization._colors import resolve_colors
        self.colors=resolve_colors(colors)

    @property
    def data(self):return copy.deepcopy(self._data)
    def __repr__(self):return f"Grid diagrams for {self._data['knot']}: {', '.join(self.panels)}"
    def panel(self,which='plat',*,view='2d'):
        which='plat' if str(which).lower() in ('plat','knot') else str(which).upper()
        if which not in ('plat','U','V'):raise ValueError("Choose 'plat', 'U', or 'V'.")
        if view!='2d':raise ValueError('The grid view is 2D; use style="production" for 3D coordinates.')
        return GridDiagrams(self._data,panels=(which,),context=self.context,colors=self.colors)

    def _panel_svg(self,which):
        data=self._data['panels'][which];edges=data['edges'];events=data['crossings']
        # One common camera/scale for all three diagrams.
        allpoints=[p for d in self._data['panels'].values() for c in d['curves'] for p in c]
        low=[min(F(p[k]) for p in allpoints) for k in (0,1)]
        high=[max(F(p[k]) for p in allpoints) for k in (0,1)]
        scale=min(420/float(high[0]-low[0]),420/float(high[1]-low[1]))
        def screen(p):return (240+float(F(p[0])-(low[0]+high[0])/2)*scale,
                             270-float(F(p[1])-(low[1]+high[1])/2)*scale)
        title={'plat':'Knot on the rectangular grid','U':'Knot + longitude','V':'Knot + longitude + meridian'}[which]
        out=[f'<rect width="480" height="550" rx="10" fill="white" stroke="#dbe1e8"/>',
             f'<text x="20" y="30" font-size="18" font-weight="600">{title}</text>']
        for axis in (0,1):
            for i in range(int(low[axis])-1,int(high[axis])+2):
                a=[low[0]-1,low[1]-1];b=[high[0]+1,high[1]+1];a[axis]=b[axis]=i
                out.append(svg_path([screen(a),screen(b)],'#edf0f4',0.7))
        hidden=set()
        if which!='plat' and not self.context:hidden={i for i,e in enumerate(edges) if e['component']==0}
        gaps={i:[] for i in range(len(edges))}
        for event in events:
            if event['over'] in hidden or event['under'] in hidden:continue
            i=event['under'];e=edges[i];axis=1 if e['vertical'] else 0
            a,b=F(e['a'][axis]),F(e['b'][axis]);t=(F(event['point'][axis])-a)/(b-a)
            radius=min(4.8/(float(abs(b-a))*scale),0.2*float(min(t,1-t)))
            gaps[i].append((float(t)-radius,float(t)+radius))
        for i,e in enumerate(edges):
            if i in hidden:continue
            color=self.colors['plat'] if e['component']==0 else self.colors[which]
            a,b=screen(e['a']),screen(e['b']);cursor=0
            def point(t):return (a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1]))
            for lo,hi in sorted(gaps[i])+[(1,1)]:
                if lo>cursor:out.append(svg_path([point(cursor),point(lo)],color,2.6))
                cursor=max(cursor,hi)
        if which!='plat':
            out.append(f'<text x="20" y="510" font-size="13" fill="#526174">Dark: knot · colored: peripheral curve · linking {data["linking"]}</text>')
        if which=='V':
            box=self._data['meridian']['box'];points=[screen(p) for p in box]
            x0=min(p[0] for p in points)-5;y0=min(p[1] for p in points)-6
            x1=max(p[0] for p in points)+5;y1=max(p[1] for p in points)+6
            out.append(f'<rect x="{x0}" y="{y0}" width="{x1-x0}" height="{y1-y0}" rx="3" '
                       f'fill="none" stroke="{self.colors["V"]}" stroke-dasharray="3 3"/>')
            out.append(f'<text x="{x0}" y="{y0-5}" font-size="14" fill="{self.colors["V"]}">+μ</text>')
        return ''.join(out)

    def svg(self):
        width=480*len(self.panels)
        panels=''.join(f'<g transform="translate({480*i},50)">{self._panel_svg(side)}</g>' for i,side in enumerate(self.panels))
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="615" viewBox="0 0 {width} 615" '
                'style="max-width:100%;height:auto;font-family:system-ui,sans-serif">'
                f'<rect width="100%" height="100%" fill="white"/><text x="16" y="30" font-size="22" font-weight="600">'
                f'{html.escape(self._data["knot"])} · GridPyM rectangular diagrams</text>{panels}</svg>')
    def _repr_svg_(self):return self.svg()
    def _repr_html_(self):return self.svg()
    def _rich_repr_(self,display_manager,**kwargs):return display_manager.types.OutputHtml(self.svg())
    def save(self,path):
        path=Path(path).expanduser()
        if path.suffix.lower()!='.svg':raise ValueError('Choose an .svg file.')
        path.write_text(self.svg());return path
