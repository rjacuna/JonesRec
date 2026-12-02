"""Lê's box and its unfolded faces, drawn from production coordinates."""
import copy
from fractions import Fraction as F
import html
from pathlib import Path
from jonesrec.visualization.planar._diagrams import svg_path
from jonesrec.visualization._colors import resolve_colors

FACES={
    'Top':(2,F(1)), 'Front':(1,F(0)), 'Bottom':(2,F(0)),
    'Back':(1,F(2)), 'Left end':(0,F(0)), 'Right end':(0,F(6)),
}


def face(a,b):
    return next((name for name,(axis,value) in FACES.items()
                 if a[axis]==b[axis]==value),None)


class BoxDiagrams:
    def __init__(self,data,*,panels=('knot','U','V'),context=True,colors=None):
        self._data=copy.deepcopy(data);self.panels=panels;self.context=context;self.colors=resolve_colors(colors)
    @property
    def data(self):return copy.deepcopy(self._data)
    def __repr__(self):return "Lê box: "+', '.join(self.panels)
    def panel(self,which='knot',*,view='box',face_labels=False):
        which='knot' if str(which).lower() in ('knot','plat') else str(which).upper()
        if which not in ('knot','U','V'):raise ValueError("Choose 'knot', 'U', or 'V'.")
        if view=='3d':return self.interactive(which)
        if view=='sage3d':return self.three_d(which)
        if view in ('net','faces','unfolded'):return self.net(which=which,face_labels=face_labels)
        if view not in ('box','2d'):raise ValueError("Choose view='box', 'faces', or '3d'.")
        return BoxDiagrams(self._data,panels=(which,),context=self.context,colors=self.colors)
    def faces(self,*,face_labels=False):
        return self.net(face_labels=face_labels)
    def net(self,*,scale=25,which='knot',format='svg',paper='A4',dpi=150,face_labels=False):
        """Unfold the box; face names and seam letters require face_labels=True."""
        from jonesrec.visualization.box._box_net import PaperNet
        return PaperNet(self._data,scale=scale,which=which,format=format,paper=paper,dpi=dpi,colors=self.colors,face_labels=face_labels)
    def net_family(self,*,count=None,scale=25,face_labels=False):
        """Yield U/V nets with 0 through count-1 γ-copies; labels are opt-in."""
        available=len(self._data['basis'])+1
        if count is None:count=available
        from operator import index
        count=index(count)
        if not 1<=count<=available:
            raise ValueError('Load at least count-1 basis copies with plot_diagrams(basis=count-1).')
        from jonesrec.visualization.box._box_net import PaperNet
        for side in ('U','V'):
            for power in range(count):
                data=copy.deepcopy(self._data)
                data['basis']=data['basis'][:power]
                yield side,power,PaperNet(data,scale=scale,which=side,colors=self.colors,face_labels=face_labels)
    def interactive(self,which=None):
        from jonesrec.visualization.box._box_interactive import BoxModel
        which=which or (self.panels[0] if len(self.panels)==1 else 'knot')
        return BoxModel(self._data,which=which,context=self.context,colors=self.colors)
    def save_still(self,path,*,which='U',dpi=300,min_clearance=3):
        """Save a peripheral 3D view with an enlarged closing-strand detail."""
        from jonesrec.visualization.box._box_stills import save_insertion_still
        return save_insertion_still(self._data,which,path,colors=self.colors,dpi=dpi,min_clearance=min_clearance)
    def save_basis_still(self,path):
        """Save a 3D view of the requested basis copies inside the knot box."""
        from jonesrec.visualization.box._basis_stills import save_basis_still
        return save_basis_still(self._data,path,colors=self.colors)
    def patches(self):
        from jonesrec.visualization.planar._diagrams import PLDiagrams
        return PLDiagrams(self._data,context=self.context,colors=self.colors).patches()
    def connectivity(self, which='V', *, timeout=None):
        """Compile the same colored source curves with the existing plotter."""
        from jonesrec.visualization.planar._diagrams import PLDiagrams
        return PLDiagrams(self._data,colors=self.colors).connectivity(which,timeout=timeout)
    def three_d(self,which='knot'):
        from sage.all import polygon3d,line3d,text3d
        vertices=[(x,y,z) for x in (1,5) for y in (0,2) for z in (0,1)]
        result=None
        for name,(axis,value) in FACES.items():
            if axis==0:
                value=1 if name=='Left end' else 5
                poly=[(value,0,0),(value,2,0),(value,2,1),(value,0,1)]
            elif axis==1:poly=[(1,value,0),(5,value,0),(5,value,1),(1,value,1)]
            else:
                lo,hi=(0,6) if value==1 else (1,5)
                poly=[(lo,0,value),(hi,0,value),(hi,2,value),(lo,2,value)]
            g=polygon3d(poly,color='#b7d5ed',opacity=0.08)
            result=g if result is None else result+g
        for i,a in enumerate(vertices):
            for b in vertices[i+1:]:
                if sum(x!=y for x,y in zip(a,b))==1:result+=line3d([a,b],color='#8497aa',thickness=1)
        if which=='knot' or self.context:
            points=[tuple(float(F(c)) for c in p) for p in self._data['curves']['plat']]
            result+=line3d(points+[points[0]],color=self.colors['plat'],thickness=4)
        if which!='knot':
            points=[tuple(float(F(c)) for c in p) for p in self._data['curves'][which]]
            roles=self._data.get('segment_roles',{}).get(which,[which]*len(points))
            for i,(a,b) in enumerate(zip(points,points[1:]+points[:1])):
                result+=line3d([a,b],color=self.colors[roles[i]],thickness=2)
        for polygon in self._data['basis']:
            points=[tuple(float(F(c)) for c in p) for p in polygon]
            result+=line3d(points+[points[0]],color=self.colors['basis'],thickness=2)
        result+=text3d('Front',(3,0,-0.15),color='#526174')
        result+=text3d('Back',(3,2,1.15),color='#526174')
        result+=text3d('Top',(3,1,1.15),color='#526174')
        return result
    def _panel_svg(self,which):
        width,height=1000,510
        def raw(p):
            x,y,z=map(float,p);return (x+0.85*y,-1.7*z-0.4*y)
        def screen(p):
            x,y=raw(p);return (70+110*x,360+110*y)
        title={'knot':"Lê’s box and knot",'U':'Longitude insertion — matrix U','V':'Longitude + meridian insertion — matrix V'}[which]
        out=[f'<rect width="{width}" height="{height}" rx="10" fill="white" stroke="#dbe1e8"/>',
             f'<text x="24" y="34" font-size="22" font-weight="600">{title}</text>']
        def polygon(points,color,opacity):
            p=' '.join(f'{x},{y}' for x,y in map(screen,points))
            return f'<polygon points="{p}" fill="{color}" fill-opacity="{opacity}" stroke="#a8b6c4" stroke-width="1"/>'
        out.append(polygon([(0,0,1),(6,0,1),(6,2,1),(0,2,1)],'#d6e9fa',0.45))
        out.append(polygon([(1,0,0),(5,0,0),(5,0,1),(1,0,1)],'#edf3f8',0.55))
        out.append(polygon([(5,0,0),(5,2,0),(5,2,1),(5,0,1)],'#dce7ef',0.4))
        vertices=[(x,y,z) for x in (1,5) for y in (0,2) for z in (0,1)]
        for i,a in enumerate(vertices):
            for b in vertices[i+1:]:
                if sum(x!=y for x,y in zip(a,b))==1:
                    hidden=(a[1]==b[1]==2 and a[2]==b[2]==0) or (a[0]==b[0]==1 and a[2]==b[2]==0)
                    out.append(svg_path([screen(a),screen(b)],'#8ca0b3',1,'stroke-dasharray="4 5"' if hidden else ''))
        curves=[]
        if which=='knot' or self.context:curves.append(('plat',self.colors['plat'],4.5))
        if which!='knot':curves.append((which,self.colors[which],2.2))
        # Draw the far surfaces first, dashed. These are face-depth cues,
        # never invented undercrossing gaps in a planar knot diagram.
        segments=[]
        for key,color,thickness in curves:
            points=[tuple(map(F,p)) for p in self._data['curves'][key]]
            roles=self._data.get('segment_roles',{}).get(key,[key]*len(points))
            for i,(a,b) in enumerate(zip(points,points[1:]+points[:1])):
                color=self.colors[roles[i]]
                hidden=face(a,b) in ('Back','Bottom')
                if key!='plat':
                    # The certified collar is inside these same faces.
                    hidden=(a[1]>1 and b[1]>1) or (a[2]<F(1,2) and b[2]<F(1,2))
                segments.append((not hidden,key,a,b,color,thickness))
        for polygon in self._data['basis']:
            points=[tuple(map(F,p)) for p in polygon]
            for a,b in zip(points,points[1:]+points[:1]):
                segments.append((True,'basis',a,b,self.colors['basis'],2))
        for near,key,a,b,color,thickness in sorted(segments,key=lambda s:(s[0],s[1]!='plat')):
            style='' if near else 'stroke-dasharray="5 5" opacity="0.42"'
            out.append(svg_path([screen(a),screen(b)],color,thickness,style))
        for label,p in [('Front face',(3,0,0)),('Top face',(3,1,1)),('Back face',(3,2,0))]:
            x,y=screen(p);dy=25 if label=='Front face' else -12
            out.append(f'<text x="{x}" y="{y+dy}" text-anchor="middle" font-size="14" fill="#526174">{label}</text>')
        out.append('<text x="24" y="420" font-size="14" fill="#526174">Dashed strands lie on the back or bottom face; the two interior strands are solid.</text>')
        out.append('<text x="24" y="445" font-size="14" fill="#526174">Dark: knot. Colored: insertion just inside its boundary collar.</text>')
        out.append('<text x="24" y="470" font-size="13" fill="#526174">Use .faces() to separate the surfaces, or view="3d" to rotate the exact geometry.</text>')
        return ''.join(out)
    def svg(self):
        width=1000;height=50+520*len(self.panels)
        name=html.escape(self._data['knot']);p,m=self._data['presentation']
        panels=''.join(f'<g transform="translate(0,{50+520*i})">{self._panel_svg(side)}</g>' for i,side in enumerate(self.panels))
        return f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}" style="max-width:100%;height:auto;font-family:system-ui,sans-serif"><rect width="100%" height="100%" fill="white"/><text x="20" y="30" font-size="23" font-weight="600">{name} · Lê’s box · b({p},{m})</text>{panels}</svg>'
    def _repr_svg_(self):return self.svg()
    def _repr_html_(self):return self.svg()
    def _rich_repr_(self,display_manager,**kwargs):return display_manager.types.OutputHtml(self.svg())
    def save(self,path):
        path=Path(path).expanduser()
        if path.suffix.lower()!='.svg':raise ValueError('Choose an .svg file.')
        path.write_text(self.svg());return path
