"""Orthogonal drawings derived from the actual production link's crossings.

The source sweep keeps Lê's boundary-arc presentation and every crossing.
No Reidemeister simplification or tabulated replacement knot is used.
"""
import copy
from fractions import Fraction as F
import html
from math import hypot
from pathlib import Path

from jonesrec.visualization.planar._diagrams import COLORS, TITLES, PLDiagrams, cross, projection, sub, svg_path

PICTURE_KEY = {
    'u': ('1', 'Upper boundary arc', 'Joins the two top endpoints along the box boundary.'),
    'v': ('2', 'Lower boundary arc', 'Joins the two bottom endpoints along the box boundary.'),
    'UV': ('3', 'Left closing strand', 'Joins the left top and bottom endpoints inside the box.'),
    'U′V′': ('4', 'Right closing strand', 'Joins the right top and bottom endpoints inside the box.'),
    'μ': ('5', 'Meridional winding', 'The winding in the colored closing segment.'),
}


def badge(x,y,text,color,radius=10):
    return (f'<circle cx="{x}" cy="{y}" r="{radius}" fill="white" stroke="{color}" stroke-width="1.5"/>'
            f'<text x="{x}" y="{y+4}" text-anchor="middle" font-size="12" font-weight="600" fill="{color}">{text}</text>')


def box_key():
    """The box and two interior strands used in Lê's Figure 3."""
    out=['<text x="18" y="22" font-size="15" font-weight="600">Box positions</text>']
    top=[(35,66),(194,66),(232,38),(73,38)]
    bottom=[(x,y+82) for x,y in top]
    for face in (top,bottom):out.append(svg_path(face+[face[0]],'#aab7c5',1))
    for a,b in zip(top,bottom):out.append(svg_path([a,b],'#aab7c5',1))
    for x in (98,169):
        out.append(svg_path([(x,54),(x,136)],COLORS['plat'],2.5))
        for y in (54,136):out.append(f'<circle cx="{x}" cy="{y}" r="3" fill="{COLORS["plat"]}"/>')
    for x,y,n in [(133,43,'1'),(133,147,'2'),(83,97,'3'),(185,97,'4')]:
        out.append(badge(x,y,n,COLORS['plat']))
    out.append('<text x="18" y="176" font-size="11" fill="#526174">Schematic: boundary-arc winding omitted.</text>')
    return ''.join(out)


def _link(curves):
    import spherogram
    edges,events,camera=projection(curves)
    visits=[[] for _ in curves]
    for n,(i,t,j,s,under) in enumerate(events):
        for e,u in ((i,t),(j,s)):
            visits[edges[e]['curve']].append((edges[e]['index'],u,n,e))
    labels={};offset=0
    for component in visits:
        component.sort();size=len(component)
        if not size:
            raise ValueError('This grid projection has a component without crossings.')
        for pos,v in enumerate(component):
            labels[v[2],v[3]]=(offset+(pos-1)%size,offset+pos)
        offset+=size
    nodes=[spherogram.Crossing(n) for n in range(len(events))]
    ends={};sources={}
    for n,(i,t,j,s,under) in enumerate(events):
        over=j if under==i else i
        a,b=labels[n,under];c,d=labels[n,over]
        ud=sub(edges[under]['a'][:2],edges[under]['b'][:2])
        ov=sub(edges[over]['b'][:2],edges[over]['a'][:2])
        positive=cross(ud,ov)>0
        ports=[a,d,b,c] if positive else [a,c,b,d]
        for port,label in enumerate(ports):
            if label in ends:
                other,slot=ends.pop(label);nodes[n][port]=nodes[other][slot]
            else:ends[label]=(n,port)
        nodes[n].make_tail(0)
        nodes[n].make_tail(3 if positive else 1)
        nodes[n].orient()
        sources[n]=[edges[under]['curve'],edges[over]['curve']]
    if ends:raise ValueError('An arc of the production link was not closed.')
    return spherogram.Link(nodes),sources,edges,events,camera


def _component_sources(link,sources):
    import spherogram
    result=[]
    for component in link.link_components:
        labels={sources[v.crossing.label][v.strand_index%2]
                for v in component if isinstance(v.crossing,spherogram.Crossing) and v.crossing.label in sources}
        if len(labels)!=1:raise ValueError('The grid layout changed a component connection.')
        result.append(labels.pop())
    return result


def _invariants(link,sources):
    ids=_component_sources(link,sources)
    writhe={i:0 for i in ids};linking={}
    for c in link.crossings:
        a,b=(ids[c.strand_components[i]] for i in (0,1))
        if a==b:writhe[a]+=c.sign
        else:
            pair=tuple(sorted((a,b)));linking[pair]=linking.get(pair,0)+c.sign
    return writhe,linking


def _validate_grid(data):
    points,arrows,events=data['points'],data['arrows'],data['crossings']
    incident={i:[] for i in range(len(points))}
    for i,(a,b) in enumerate(arrows):
        incident[a].append(i);incident[b].append(i)
    if any(len(es)!=2 or len({data['components'][e] for e in es})!=1 for es in incident.values()):
        raise ValueError('Grid vertices must continue exactly one component.')
    # Validate the complete grid, including every incidental intersection.
    crossing_by_pair={frozenset((int(u),int(o))):(int(u),int(o),str(label))
                      for u,o,_,label in events}
    found=set()
    for i,(a,b) in enumerate(arrows):
        A,B=points[a],points[b]
        if (A[0]==B[0])==(A[1]==B[1]):raise ValueError('Grid edge is not axis aligned.')
        for j,(c,d) in enumerate(arrows[:i]):
            C,D=points[c],points[d]
            if a in (c,d) or b in (c,d):continue
            if (A[0]==B[0])==(C[0]==D[0]):
                axis=1 if A[0]==B[0] else 0
                if A[1-axis]==C[1-axis] and max(min(A[axis],B[axis]),min(C[axis],D[axis]))<=min(max(A[axis],B[axis]),max(C[axis],D[axis])):
                    raise ValueError('Grid strands overlap.')
                continue
            v,h=( (A,B),(C,D)) if A[0]==B[0] else ((C,D),(A,B))
            p=(v[0][0],h[0][1])
            if min(v[0][1],v[1][1])<=p[1]<=max(v[0][1],v[1][1]) and min(h[0][0],h[1][0])<=p[0]<=max(h[0][0],h[1][0]):
                if p in (A,B,C,D):raise ValueError('A crossing touches a grid corner.')
                pair=frozenset((i,j))
                if pair not in crossing_by_pair:raise ValueError('An extra crossing appeared in the grid.')
                found.add(pair)
    if found!=set(crossing_by_pair):raise ValueError('A production crossing was lost in the grid.')


def construct(production):
    from jonesrec.visualization.planar._le_grid import panel
    result={'schema':'jonesrec.le-grid.v1','production':production,'panels':{}}
    for side in ('U','V'):
        data=panel(production,side)
        _validate_grid(data)
        curves=[{'points':[tuple(map(F,p)) for p in production['curves'][key]],'color':COLORS[key]}
                for key in ('plat',side)]
        curves += [{'points':[tuple(map(F,p)) for p in polygon],'color':COLORS['basis']}
                   for polygon in production['basis']]
        link,sources,source_edges,source_crossings,_=_link(curves)
        if sorted(int(c[3]) for c in data['crossings'])!=list(range(len(source_crossings))):
            raise ValueError('The grid must retain each source crossing exactly once.')
        for under,over,_,n in data['crossings']:
            i,t,j,s,original_under=source_crossings[int(n)]
            original_over=j if original_under==i else i
            if (data['components'][under],data['components'][over])!=(source_edges[original_under]['curve'],source_edges[original_over]['curve']):
                raise ValueError('The grid changed a source crossing component.')
        writhe,linking=_invariants(link,sources)
        data['source_writhe']=data['display_writhe']={str(i):v for i,v in writhe.items()}
        data['framing_offsets']={str(i):0 for i in writhe}
        data['linking']={','.join(map(str,k)):v//2 for k,v in linking.items()}
        result['panels'][side]=data
    return result


class ProductionGrid:
    def __init__(self,data,*,panels=('U','V'),context=True,colors=None):
        self._data=copy.deepcopy(data);self.panels=panels;self.context=context
        from jonesrec.visualization._colors import resolve_colors
        self.colors=resolve_colors(colors)
    @property
    def data(self):return copy.deepcopy(self._data)
    def __repr__(self):return 'Production grid diagrams: '+', '.join(self.panels)
    def panel(self,which='U',*,view='2d'):
        if which.lower() in ('knot','plat') or view!='2d':
            return PLDiagrams(self._data['production'],context=self.context,colors=self.colors).panel(which,view=view)
        which=which.upper()
        if which not in ('U','V'):raise ValueError("Choose 'knot', 'U', or 'V'.")
        return ProductionGrid(self._data,panels=(which,),context=self.context,colors=self.colors)
    def patches(self):return PLDiagrams(self._data['production'],colors=self.colors).patches()
    def _panel_svg(self,side,width=1280,height=810):
        d=self._data['panels'][side];points=d['points'];arrows=d['arrows']
        xmin,ymin=(min(p[i] for p in points) for i in (0,1))
        xmax,ymax=(max(p[i] for p in points) for i in (0,1))
        sx=(width-110)/(xmax-xmin);sy=420/(ymax-ymin)
        def screen(p):return (55+(p[0]-xmin)*sx,110+(p[1]-ymin)*sy)
        title='Longitude insertion — produces matrix U' if side=='U' else 'Longitude + meridian insertion — produces matrix V'
        out=[f'<rect width="{width}" height="{height}" rx="10" fill="white" stroke="#dbe1e8"/>',
             f'<text x="20" y="32" font-size="21" font-weight="600">{title}</text>',
             svg_path([(22,54),(55,54)],self.colors['plat'],2.5),
             '<text x="64" y="59" font-size="13" fill="#526174">Knot</text>',
             svg_path([(132,54),(165,54)],self.colors[side],2.5),
             '<text x="174" y="59" font-size="13" fill="#526174">Peripheral insertion</text>',
             '<text x="400" y="59" font-size="13" fill="#526174">A gap marks the underpassing strand.</text>']
        for x in range(xmin,xmax+1,10):out.append(svg_path([screen((x,ymin)),screen((x,ymax))],'#edf0f4',0.7))
        for y in range(ymin,ymax+1,10):out.append(svg_path([screen((xmin,y)),screen((xmax,y))],'#edf0f4',0.7))
        hidden={i for i,c in enumerate(d['components']) if c==0 and not self.context}
        gaps={i:[] for i in range(len(arrows))}
        for under,over,_,label in d['crossings']:
            if under in hidden or over in hidden:continue
            A,B=(points[v] for v in arrows[under]);C,D=(points[v] for v in arrows[over])
            vertical=A[0]==B[0];axis=1 if vertical else 0
            point=(A[0],C[1]) if vertical else (C[0],A[1])
            t=(point[axis]-A[axis])/(B[axis]-A[axis])
            radius=min(4.5/(abs(B[axis]-A[axis])*(sy if vertical else sx)),0.35*min(t,1-t))
            gaps[under].append((t-radius,t+radius))
        for i,(a,b) in enumerate(arrows):
            if i in hidden:continue
            A,B=screen(points[a]),screen(points[b]);cursor=0
            ci=d['components'][i];color=self.colors['plat' if ci==0 else side if ci==1 else 'basis']
            def point(t):return (A[0]+t*(B[0]-A[0]),A[1]+t*(B[1]-A[1]))
            for lo,hi in sorted(gaps[i])+[(1,1)]:
                if lo>cursor:out.append(svg_path([point(cursor),point(lo)],color,2.3))
                cursor=max(cursor,hi)
        for tag in PICTURE_KEY:
            if not self.context and tag!='μ':continue
            tagged=[i for i,t in enumerate(d.get('arrow_tags',[])) if t==tag]
            if not tagged:continue
            i=max(tagged,key=lambda i:hypot(*sub(screen(points[arrows[i][0]]),screen(points[arrows[i][1]]))))
            a,b=(screen(points[v]) for v in arrows[i]);x=(a[0]+b[0])/2;y=(a[1]+b[1])/2
            color=self.colors[side] if tag=='μ' else self.colors['plat']
            cx,cy={'u':(x,85),'v':(x,557),'UV':(24,y),'U′V′':(width-24,y),'μ':(220,557)}[tag]
            out.append(svg_path([(cx,cy),(x,y)],color,1,'stroke-dasharray="2 4" opacity="0.65"'))
            out.append(f'<circle cx="{x}" cy="{y}" r="3" fill="{color}"/>')
            out.append(badge(cx,cy,PICTURE_KEY[tag][0],color))
        out.append('<rect x="16" y="585" width="1248" height="210" rx="8" fill="#f5f7fa"/>')
        out.append('<g transform="translate(24,591)">'+box_key()+'</g>')
        for tag,(number,label,description) in PICTURE_KEY.items():
            if not self.context and tag!='μ':continue
            if tag=='μ' and not any(t=='μ' for t in d.get('arrow_tags',[])):continue
            index=int(number)-1;col=index%2;row=index//2;x=330+450*col;y=615+58*row
            color=self.colors[side] if tag=='μ' else self.colors['plat']
            out.append(badge(x,y,number,color))
            out.append(f'<text x="{x+19}" y="{y+4}" font-size="14" font-weight="600">{label}</text>')
            out.append(f'<text x="{x+19}" y="{y+23}" font-size="11" fill="#526174">{description}</text>')
        return ''.join(out)
    def svg(self):
        width=1280;height=50+820*len(self.panels)
        name=html.escape(self._data['production']['knot'])
        p,m=self._data['production']['presentation']
        panels=''.join(f'<g transform="translate(0,{50+820*i})">{self._panel_svg(side)}</g>' for i,side in enumerate(self.panels))
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" '
                f'style="max-width:100%;height:auto;font-family:system-ui,sans-serif"><rect width="100%" height="100%" fill="white"/>'
                f'<text x="18" y="32" font-size="24" font-weight="600">{name} · Lê production diagrams · b({p},{m})</text>{panels}</svg>')
    def _repr_svg_(self):return self.svg()
    def _repr_html_(self):return self.svg()
    def _rich_repr_(self,display_manager,**kwargs):return display_manager.types.OutputHtml(self.svg())
    def save(self,path):
        path=Path(path).expanduser()
        if path.suffix.lower()!='.svg':raise ValueError('Choose an .svg file.')
        path.write_text(self.svg());return path
