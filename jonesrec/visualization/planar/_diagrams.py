"""Vector views of the actual PL production polygons, with exact crossing tests."""
import copy
from fractions import Fraction as F
import html
from math import hypot
from pathlib import Path

from jonesrec.visualization._colors import DEFAULT_COLORS as COLORS, resolve_colors
TITLES={'plat':'Lê two-bridge box presentation','U':'U · longitude insertion','V':'V · longitude + meridian'}


def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def interpolate(a,b,t):return tuple(x+t*(y-x) for x,y in zip(a,b))


def svg_path(points,color,thickness=1.9,style=''):
    d=' '.join(('M' if i==0 else 'L')+f'{x:.5f},{y:.5f}' for i,(x,y) in enumerate(points))
    return f'<path d="{d}" fill="none" stroke="{color}" stroke-width="{thickness}" stroke-linejoin="round" stroke-linecap="round" {style}/>'


def edge_svg(edges,crossings,screen,thickness=1.9):
    locations=[[] for _ in edges];gaps=[[] for _ in edges]
    for i,t,j,s,under in crossings:
        locations[i].append(float(t));locations[j].append(float(s))
    for i,t,j,s,under in crossings:
        n=under;u=float(t if under==i else s);edge=edges[n]
        length=hypot(*sub(screen(edge['b']),screen(edge['a'])))
        distances=[abs(u-v) for v in [0,1,*locations[n]] if abs(u-v)>1e-13]
        radius=min(4.5/length,0.32*min(distances))
        gaps[n].append((max(0,u-radius),min(1,u+radius)))
    out=[]
    for i,edge in enumerate(edges):
        intervals=[];cursor=0
        for lo,hi in sorted(gaps[i]):
            if cursor<lo:intervals.append((cursor,lo))
            cursor=max(cursor,hi)
        if cursor<1:intervals.append((cursor,1))
        A,B=screen(edge['a']),screen(edge['b'])
        for lo,hi in intervals:
            out.append(svg_path([interpolate(A,B,lo),interpolate(A,B,hi)],edge['color'],thickness))
    return ''.join(out)


def projection(curves,*,camera=None):
    """Find a nondegenerate linear camera, without moving any source vertex.

    Project (x,y,z) to (x+a*z,y+b*z), keeping z as crossing depth. Rejected
    cameras have overlapping edges, collapsed edges, or endpoint crossings.
    """
    for attempt in range(48):
        base_a,base_b=camera if camera is not None else (F(13,37),F(11,31))
        a,b=base_a+F(attempt,37),base_b+F(attempt*attempt,31)
        edges=[]
        for ci,curve in enumerate(curves):
            vertices=curve['points'];n=len(vertices)
            pairs=list(zip(vertices,vertices[1:]+vertices[:1])) if curve.get('closed',True) else list(zip(vertices,vertices[1:]))
            for i,(u,v) in enumerate(pairs):
                def project(p):return (p[0]+a*p[2],p[1]+b*p[2],p[2])
                edges.append({'a':project(u),'b':project(v),'curve':ci,'index':i,
                              'edge_count':len(pairs),'closed':curve.get('closed',True),
                              'color':curve.get('segment_colors',[curve['color']]*len(pairs))[i],
                              'style':curve.get('style','')})
        crossings=[];valid=True
        for i,first in enumerate(edges):
            A,B=first['a'],first['b'];u=sub(B[:2],A[:2])
            if u==(0,0):valid=False;break
            for j,second in enumerate(edges[:i]):
                same=first['curve']==second['curve']
                adjacent=(same and (abs(first['index']-second['index'])==1 or
                    (first['closed'] and abs(first['index']-second['index'])==first['edge_count']-1)))
                if adjacent:continue
                C,D=second['a'],second['b'];v=sub(D[:2],C[:2]);w=sub(C[:2],A[:2]);det=cross(u,v)
                if not det:
                    if cross(w,u)==0 and all(max(min(A[k],B[k]),min(C[k],D[k]))<=
                                              min(max(A[k],B[k]),max(C[k],D[k])) for k in (0,1)):
                        valid=False;break
                    continue
                t,s=cross(w,v)/det,cross(w,u)/det
                if not (0<=t<=1 and 0<=s<=1):continue
                if t in (0,1) or s in (0,1):valid=False;break
                z1,z2=A[2]+t*(B[2]-A[2]),C[2]+s*(D[2]-C[2])
                if z1==z2:
                    raise ValueError('Displayed curves intersect in 3D; crossing depth is undefined.')
                crossings.append((i,t,j,s,i if z1<z2 else j))
            if not valid:break
        if valid:return edges,crossings,(a,b)
    raise ValueError('Could not find a generic display projection for these polygons.')


class PLDiagrams:
    """Notebook SVG gallery backed by exact coordinates; native 3D on request."""
    def __init__(self,data,*,context=True,panels=('plat','U','V'),patch_only=False,colors=None):
        self._data=copy.deepcopy(data)
        self.context=bool(context);self.panels=tuple(panels)
        self.patch_only=patch_only
        self.colors=resolve_colors(colors)

    @property
    def data(self):return copy.deepcopy(self._data)

    def __repr__(self):
        return f"PL diagrams for {self._data['knot']}: {', '.join(self.panels)}"

    def _curves(self,which):
        points=lambda key:[tuple(map(F,p)) for p in self._data['curves'][key]]
        curves=[{'points':points(which),'color':self.colors[which]}]
        if which in self._data.get('segment_roles',{}):
            curves[0]['segment_colors']=[self.colors[r] for r in self._data['segment_roles'][which]]
        if which!='plat':
            heights=[v[2] for v in curves[0]['points']]
            for x in (1,5):
                curves.append({'points':[(F(x),F(1),min(heights)-F(1,6)),
                                         (F(x),F(1),max(heights)+F(1,6))],
                               'closed':False,'color':self.colors['puncture']})
            for polygon in self._data['basis']:
                curves.append({'points':[tuple(map(F,p)) for p in polygon], 'color':self.colors['basis']})
        return curves

    def panel(self,which='plat',*,view='2d'):
        which='plat' if str(which).lower() in ('plat','knot') else str(which).upper()
        if which not in TITLES:raise ValueError("Choose 'plat', 'U', or 'V'.")
        if view=='2d':return PLDiagrams(self._data,context=self.context,colors=self.colors,panels=(which,))
        if view=='patch' and which!='plat':
            return PLDiagrams(self._data,context=self.context,colors=self.colors,panels=(which,),patch_only=True)
        if view!='3d':raise ValueError("view must be '2d', 'patch' (U/V), or '3d'.")
        from sage.all import line3d
        result=None
        curves=self._curves(which)
        if self.context and which!='plat':
            curves.insert(0,{'points':[tuple(map(F,p)) for p in self._data['curves']['plat']],
                             'color':'#a5afba','opacity':0.25})
        for curve in curves:
            points=curve['points']
            if curve.get('closed',True):points=points+[points[0]]
            for i,(a,b) in enumerate(zip(points,points[1:])):
                color=curve.get('segment_colors',[curve['color']]*(len(points)-1))[i]
                graphic=line3d([tuple(map(float,a)),tuple(map(float,b))],color=color,
                               thickness=3,opacity=curve.get('opacity',1))
                result=graphic if result is None else result+graphic
        return result

    def patches(self):
        """Compare just the U/V closing segments at the same local scale."""
        return PLDiagrams(self._data,context=self.context,colors=self.colors,panels=('U','V'),patch_only=True)

    def meridian_comparison(self):
        """Retired. Use the colored source and the connectivity renderer."""
        raise NotImplementedError("meridian_comparison is retired. Use connectivity('V').plot().")

    def connectivity(self, which='V', *, timeout=None):
        """Project these same colored 3D strands to a connectivity diagram."""
        from jonesrec import _backend
        from jonesrec.connectivity import ConnectivityDiagram
        spec=_backend.call('peripheral_connectivity',{'geometry':self.data,'side':which},timeout=timeout)
        return ConnectivityDiagram(spec,title=self._data['knot']+' '+which)

    def _patch_curves(self,which):
        """An invertible affine magnification of the actual 3D closing path.

        Scale transverse coordinates by the certified radius and height by
        the patch height. Interchange axes so height is vertical on screen;
        depth is negative transverse y, preserving spatial handedness.
        """
        patch=self._data['patches'][which]
        points=[tuple(map(F,p)) for p in patch['points']]
        radius=F(patch['radius']);bottom,top=points[0][2],points[-1][2]
        normalized=[((x-1)/radius,(z-bottom)/(top-bottom),-(y-1)/radius) for x,y,z in points]
        curve={'points':normalized,'closed':False,'color':self.colors[which]}
        if which in self._data.get('segment_roles',{}):
            roles=self._data['segment_roles'][which]
            curve['segment_colors']=[self.colors[r] for r in roles[len(roles)-len(points)+1:]]
        return [curve,
                {'points':[(F(0),F(-1,8),F(0)),(F(0),F(9,8),F(0))],
                 'closed':False,'color':self.colors['puncture']}]

    def _patch_svg(self,which,width=480,height=330):
        patch=self._data['patches'][which]
        edges,crossings,_=projection(self._patch_curves(which),
            camera=(F(2,5),F(1,10*max(1,abs(patch['turns'])))))
        xy=[v for edge in edges for v in (edge['a'],edge['b'])]
        bounds=[(min(float(v[k]) for v in xy),max(float(v[k]) for v in xy)) for k in (0,1)]
        # Keep the puncture and the unit-radius closing path in the same
        # horizontal frame for U and V, including a zero-turn straight path.
        bounds[0]=(min(-1.1,bounds[0][0]),max(1.1,bounds[0][1]))
        scale=min((width-150)/(bounds[0][1]-bounds[0][0]),
                  (height-100)/(bounds[1][1]-bounds[1][0]))
        def screen(v):return (width/2+(float(v[0])-sum(bounds[0])/2)*scale,
                             height/2+14-(float(v[1])-sum(bounds[1])/2)*scale)
        turns=patch['turns'];direction='no winding' if turns==0 else ('positive' if turns>0 else 'negative')
        out=[f'<rect x="14" y="0" width="{width-28}" height="{height}" rx="10" fill="#f4f7fb"/>',
             f'<text x="28" y="27" font-size="16" font-weight="600">{which} · meridional closing segment A</text>',
             f'<text x="28" y="48" font-size="13" fill="#526174">{abs(turns)} turn(s), {direction} · peripheral slope {patch["slope"]}</text>',
             edge_svg(edges,crossings,screen,2.8)]
        # Arrowheads follow the actual bottom-to-top orientation. Each PL
        # segment gets a small arrow, so the helix winding is visible.
        for edge in edges:
            if edge['curve']!=0:continue
            A,B=screen(edge['a']),screen(edge['b']);length=hypot(*sub(B,A))
            if length<12:continue
            ux,uy=(B[0]-A[0])/length,(B[1]-A[1])/length
            x,y=interpolate(A,B,0.5)
            out.append(svg_path([(x-5*ux+3*uy,y-5*uy-3*ux),(x,y),
                                 (x-5*ux-3*uy,y-5*uy+3*ux)],self.colors[which],2))
        out.append(f'<text x="28" y="{height-30}" font-size="11" fill="#526174">Dark vertical strand: fixed puncture.</text>')
        out.append(f'<text x="28" y="{height-12}" font-size="11" fill="#526174">Transverse scale enlarged; over/under depth retained.</text>')
        return ''.join(out)

    def _panel_svg(self,which,width=480,height=760):
        curves=self._curves(which);edges,crossings,camera=projection(curves)
        xy=[v for edge in edges for v in (edge['a'],edge['b'])]
        low=[min(float(v[k]) for v in xy) for k in (0,1)]
        high=[max(float(v[k]) for v in xy) for k in (0,1)]
        drawing_height=270
        scale=min((width-44)/(high[0]-low[0]),drawing_height/(high[1]-low[1]))
        def screen(v):return (width/2+(float(v[0])-(low[0]+high[0])/2)*scale,
                             185-(float(v[1])-(low[1]+high[1])/2)*scale)
        path=svg_path
        out=[f'<rect width="{width}" height="{height}" rx="12" fill="#fff" stroke="#dbe1e8"/>',
             f'<text x="20" y="30" font-size="17" font-weight="600">{html.escape(TITLES[which])}</text>']
        if self.context and which!='plat':
            a,b=camera
            ref=[screen((F(x)+a*F(z),F(y)+b*F(z),F(z))) for x,y,z in self._data['curves']['plat']]
            out.append(path(ref+[ref[0]],'#9aa8b7',0.9,'stroke-dasharray="3 3" opacity="0.55"'))
        out.append(edge_svg(edges,crossings,screen))
        if which=='plat':
            out.append('<text x="20" y="362" font-size="12" fill="#526174">Exact PL knot polygon · straight edges · over/under gaps</text>')
        else:
            out.append('<text x="20" y="350" font-size="12" fill="#526174">Colored: insertion · dark: fixed puncture strands</text>')
            if self.context:out.append('<text x="20" y="370" font-size="12" fill="#526174">Dashed gray: knot reference (not an evaluated component)</text>')
            if self._data['basis']:
                out.append(f'<text x="20" y="390" font-size="12" fill="{self.colors["basis"]}">Basis links: {len(self._data["basis"])}</text>')
            a,b=camera
            patch=self._data['patches'][which]
            local=[screen((F(x)+a*F(z),F(y)+b*F(z),F(z))) for x,y,z in patch['points']]
            x0=min(p[0] for p in local)-7;y0=min(p[1] for p in local)-7
            x1=max(p[0] for p in local)+7;y1=max(p[1] for p in local)+7
            out.append(f'<rect x="{x0}" y="{y0}" width="{x1-x0}" height="{y1-y0}" '
                       f'rx="3" fill="none" stroke="{self.colors[which]}" stroke-dasharray="4 3"/>')
            out.append(f'<text x="{x0-12}" y="{y0-2}" font-size="14" font-weight="600" fill="{self.colors[which]}">A</text>')
            out.append(f'<g transform="translate(0,410)">{self._patch_svg(which)}</g>')
        return ''.join(out)

    def svg(self):
        width=480*len(self.panels);height=440 if self.patch_only else 820
        p,m=self._data['presentation'];name=html.escape(self._data['knot'])
        header=f'<text x="16" y="28" font-size="21" font-weight="600">{name} · b({p},{m})</text>'
        panels=''.join(f'<g transform="translate({480*i},48)">'+
                       (self._patch_svg(side,height=370) if self.patch_only else self._panel_svg(side))+'</g>'
                       for i,side in enumerate(self.panels))
        return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" '
                f'width="{width}" height="{height}" role="img" aria-label="Lê two-bridge and peripheral insertion diagrams" '
                f'style="max-width:100%;height:auto;font-family:system-ui,sans-serif;color:#223b5b">'
                f'<rect width="100%" height="100%" fill="white"/>{header}{panels}</svg>')

    def _repr_svg_(self):return self.svg()
    def _repr_html_(self):return self.svg()
    def _rich_repr_(self,display_manager,**kwargs):
        return display_manager.types.OutputHtml(self.svg())

    def save(self,path):
        path=Path(path).expanduser()
        if path.suffix.lower()!='.svg':raise ValueError('Save the vector diagram with a .svg extension.')
        path.write_text(self.svg())
        return path
