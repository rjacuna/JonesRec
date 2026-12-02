"""A six-face, dimensionally faithful paper net for Lê's box with a 4 x 2 x 1 body and flat top end flaps."""
import copy
from jonesrec.visualization._colors import resolve_colors
from jonesrec._notebook import NotebookObject
from fractions import Fraction as F
import html
import base64
import io
from pathlib import Path
from jonesrec.visualization.box._box_diagrams import face
from jonesrec.visualization.box._box_flaps import flaps

RECTS={'Top':(2,1,6,3),'Front':(2,0,6,1),'Back':(2,3,6,4),
       'Bottom':(2,4,6,6),'Left end':(1,4,2,6),'Right end':(6,4,7,6)}


def flatten(name,p):
    x,y,z=map(F,p)
    return {'Top':(x+1,y+1),'Front':(x+1,z),'Back':(x+1,4-z),
            'Bottom':(x+1,6-y),'Left end':(2-z,6-y),'Right end':(6+z,6-y)}[name]


def assemble(name,p):
    u,v=map(F,p)
    return {'Top':(u-1,v-1,F(1)),'Front':(u-1,F(0),v),
            'Back':(u-1,F(2),4-v),'Bottom':(u-1,6-v,F(0)),
            'Left end':(F(1),6-v,2-u),'Right end':(F(5),6-v,u-6)}[name]


def basis_projection(polygon,*,display_height=None):
    """Face diagram of a horizontal γ-loop, viewed from outside each face.

    Front/back runs lie inside the box and pass under boundary strands.
    End runs lie outside the end faces and pass over the closing strands.
    Face edges join these four projected runs when the net is assembled.
    """
    points=[tuple(map(F,p)) for p in polygon]
    height=points[0][2]
    if any(p[2]!=height for p in points):raise ValueError('Expected a horizontal basis loop.')
    if display_height is not None:height=F(display_height)
    if not (min(p[0] for p in points)<1<5<max(p[0] for p in points)
            and 0<min(p[1] for p in points)<1<max(p[1] for p in points)<2):
        raise ValueError('Expected the basis rectangle surrounding both closing strands.')
    return [('Front',[(1,0,height),(5,0,height)],-1),
            ('Right end',[(5,0,height),(5,2,height)],1),
            ('Back',[(5,2,height),(1,2,height)],-1),
            ('Left end',[(1,2,height),(1,0,height)],1)]


def basis_net_paths(data,spacing):
    """Separate parallel γ-copies vertically for a legible face diagram.

    This is a display isotopy: the source rectangles and their nesting remain
    untouched. Every run stays inside Front/Back and outside the end faces.
    """
    count=len(data['basis'])
    step=min(float(spacing),.6/max(1,count-1))
    paths=[];depths=[]
    for i,polygon in enumerate(data['basis']):
        height=.5+(i-(count-1)/2)*step
        for name,path,depth in basis_projection(polygon,display_height=height):
            paths.append([tuple(map(float,flatten(name,p))) for p in path])
            depths.append([depth,depth])
    return paths,depths


def overlap(a,b):
    """Positive-area overlap of convex polygons; touching is allowed."""
    for polygon in (a,b):
        for p,q in zip(polygon,polygon[1:]+polygon[:1]):
            axis=(p[1]-q[1],q[0]-p[0])
            A=[axis[0]*x+axis[1]*y for x,y in a];B=[axis[0]*x+axis[1]*y for x,y in b]
            if max(A)<=min(B) or max(B)<=min(A):return False
    return True


def construction():
    faces={n:[(F(a),F(b)),(F(c),F(b)),(F(c),F(d)),(F(a),F(d))]
           for n,(a,b,c,d) in RECTS.items()}
    panels=[[(F(x),F(y)) for x,y in rect] for rect in
            [[(0,1),(1,1),(1,3),(0,3)],[(7,1),(8,1),(8,3),(7,3)]]]
    wings=[[(F(x),F(y)) for x,y in rect] for rect in
           [[(1,1),(2,1),(2,3),(1,3)],[(6,1),(7,1),(7,3),(6,3)]]]
    edges={}
    for name,polygon in faces.items():
        for a,b in zip(polygon,polygon[1:]+polygon[:1]):
            key=tuple(sorted((assemble(name,a),assemble(name,b))))
            edges.setdefault(key,[]).append({'face':name,'a':a,'b':b})
    folds=[];seams=[];tabs=[]
    for key,parts in sorted(edges.items()):
        if len(parts)!=2:raise ValueError('A box edge must join two faces.')
        a,b=parts
        if {a['a'],a['b']}=={b['a'],b['b']}:
            folds.append({'edge':key,'parts':parts});continue
        tab=None;owner=None
        for part in parts:
            p,q=part['a'],part['b'];dx,dy=q[0]-p[0],q[1]-p[1];length=abs(dx)+abs(dy)
            normal=(dy/length,-dx/length) # polygons are clockwise in SVG coordinates
            tangent=(dx/length,dy/length)
            width=F(11,50);inset=F(1,6)
            candidate=[p,q,(q[0]+width*normal[0]-inset*tangent[0],q[1]+width*normal[1]-inset*tangent[1]),
                       (p[0]+width*normal[0]+inset*tangent[0],p[1]+width*normal[1]+inset*tangent[1])]
            if not any(overlap(candidate,poly) for poly in [*faces.values(),*panels,*wings,*tabs]):
                tab=candidate;owner=part;break
        if tab is None:raise ValueError('No nonoverlapping glue tab fits this seam.')
        tabs.append(tab);seams.append({'label':chr(65+len(seams)),'edge':key,'parts':parts,'tab':tab,'owner':owner})
    if len(folds)!=5 or len(seams)!=7:raise ValueError('A six-face tree net needs five folds and seven paired seams.')
    return {'faces':faces,'folds':folds,'seams':seams,'tabs':tabs,'flaps':panels,'wings':wings}


class PaperNet(NotebookObject):
    """An unfolded box; face names and matching-edge letters are opt-in."""
    def __init__(self,data,*,scale=25,which='knot',format='svg',paper='A4',dpi=150,colors=None,face_labels=False):
        self._data=copy.deepcopy(data);self.scale=float(scale)
        self.colors=resolve_colors(colors)
        self.face_labels=bool(face_labels)
        if which not in ('knot','U','V'):raise ValueError("Choose 'knot', 'U', or 'V'.")
        self.which=which
        self.format=str(format).lower()
        if self.format == 'jpg':self.format='jpeg'
        if self.format not in ('svg','png','jpeg','pdf'):
            raise ValueError("format must be 'svg', 'png', 'jpeg', or 'pdf'.")
        self.paper=str(paper).lower()
        if self.paper not in ('a4','letter'):raise ValueError("paper must be 'A4' or 'letter'.")
        self.dpi=float(dpi)
        if not 0 < self.dpi < float('inf'):raise ValueError('dpi must be positive and finite.')
        if not 10<=self.scale<=26:raise ValueError('scale must be 10..26 mm per box unit to fit A4 landscape.')
        self.geometry=construction()
        self.parallel_layout=None
        if which!='knot':
            from jonesrec.visualization.box._net_parallel import make_layout
            self.parallel_layout=make_layout(self._data,which)
        self.enlargement=self.parallel_layout['expansion'] if self.parallel_layout else 1.
        self.page_size=(297*self.enlargement,210*self.enlargement)
        if self.parallel_layout:
            gap=self.parallel_layout['clearance']*self.enlargement
        else:
            from jonesrec.visualization.box._net_parallel import make_layout
            gap=make_layout(self._data,'U')['baseline']
        self.strand_width=min(.55,self.scale*gap*.3)
    @property
    def data(self):return copy.deepcopy(self._data)
    def __repr__(self):return f"Paper box net: {self.scale*4:g} x {self.scale*2:g} x {self.scale:g} mm"
    def primitives(self, *, print_scale=1):
        g=self.geometry;out=[];s=self.scale;origin=((297-8*s)/2,23)
        def P(p):return (origin[0]+float(p[0])*s,origin[1]+float(p[1])*s)
        def line(points,color='#273444',width=.25,dash=None,fill=None):
            out.append({'kind':'path','points':[P(p) for p in points],'color':color,'width':width,'dash':dash,'fill':fill})
        def text(x,y,value,size=3,color='#273444',anchor='start'):
            out.append({'kind':'text','point':(x,y),'text':value,'size':size,'color':color,'anchor':anchor})
        count=len(self._data['basis'])
        title={'knot':"Le's box"+(' with basis loop γ' if count else ''),'U':"lambda (longitude)",'V':"lambda + mu (longitude + meridian)"}[self.which]
        if self.which!='knot':title+=f' + {count} '+('copy' if count==1 else 'copies')+' of γ'
        text(12,10,f"{self._data['knot']} - {title}",4.3)
        text(12,16,f"Print at 100%. Box body: {4*s*self.enlargement*print_scale:.1f} x {2*s*self.enlargement*print_scale:.1f} x {s*self.enlargement*print_scale:.1f} mm.",3)
        for name,polygon in g['faces'].items():
            line(polygon+[polygon[0]],color='none',fill='#f5f8fb')
            if self.face_labels:
                a,b,c,d=RECTS[name];x,y=P((F(a+c,2),F(b)+(F(2,5) if name.endswith('end') else F(1,5))))
                text(x,y,name,3,'#697b8e','middle')
        for wing in g['wings']:
            line(wing+[wing[0]],color='none',fill='#f5f8fb')
            line([wing[0],wing[1]])
            line([wing[2],wing[3]])
        for flap in flaps(self._data):
            panel=[(x+1,y+1) for x,y,z in flap['panel']]
            if self.parallel_layout:
                margin=2*self.parallel_layout['width']
                panel=[(float(x)-margin if x==0 else float(x)+margin if x==8 else x,y) for x,y in panel]
            line(panel+[panel[0]],color='none',fill='#f5f8fb')
            h=flap['hinge']+1
            # The shared top edge is a hinge, never a cut or glue seam.
            for a,b in zip(panel,panel[1:]+panel[:1]):
                if a[0]==b[0]==h:continue
                line([a,b])
            line([(h,1),(h,3)],'#3680ad',.4,[1.5,1])
            for segment in flap['segments']:
                line([(x+1,y+1) for x,y,z in segment],self.colors['plat'],self.strand_width)
            if self.face_labels:
                x,y=P((h+(-F(1,2) if h==1 else F(1,2)),F(6,5)))
                text(x,y,'Fold back',2.5,'#697b8e','middle')
        # One common set of primitives drives both SVG and PDF exports.
        for fold in g['folds']:
            a=fold['parts'][0];line([a['a'],a['b']],'#3680ad',.25,[1.5,1])
        for seam in g['seams']:
            tab=seam['tab'];line(tab+[tab[0]],color='none',fill='#f5f8fb')
            line(tab[1:]+tab[:1])
            owner=seam['owner'];line([owner['a'],owner['b']],'#3680ad',.25,[1.5,1])
            for part in seam['parts']:
                if part is not owner and not (part['face']=='Top' and part['a'][0]==part['b'][0]):line([part['a'],part['b']])
                if self.face_labels:
                    a,b=part['a'],part['b'];dx,dy=b[0]-a[0],b[1]-a[1];length=abs(dx)+abs(dy)
                    mid=((a[0]+b[0])/2,(a[1]+b[1])/2)
                    # Tab owner is labelled outside; matching edge inside.
                    sign=1 if part is owner else -1
                    x,y=P((mid[0]+sign*dy/length*F(1,9),mid[1]-sign*dx/length*F(1,9)))
                    text(x,y-1.7 if dx==0 else y+.9,seam['label'],2.6,'#516174','middle')
        points=[tuple(map(F,p)) for p in self._data['curves']['plat']]
        if self.which=='knot':
            face_paths={name:[] for name in RECTS}
            for a,b in zip(points,points[1:]+points[:1]):
                # The closing vertical strands lie on the inset end faces.
                if a[0]==b[0]==1 and a[1]==b[1] and a[2]!=b[2]:
                    name='Left end'
                elif a[0]==b[0]==5 and a[1]==b[1] and a[2]!=b[2]:
                    name='Right end'
                else:
                    name=face(a,b)
                if name:face_paths[name].append([flatten(name,a),flatten(name,b)])
            if self._data['basis']:
                from jonesrec.visualization.box._parallel_layout import cut_underpasses
                projected={name:[] for name in RECTS}
                for polygon in self._data['basis']:
                    for name,path,depth in basis_projection(polygon):
                        projected[name].append(([flatten(name,p) for p in path],depth))
                for name,knot_paths in face_paths.items():
                    paths=knot_paths+[path for path,depth in projected[name]]
                    depths=[[0,0] for path in knot_paths]+[[depth,depth] for path,depth in projected[name]]
                    groups=[0]*len(knot_paths)+[1]*len(projected[name])
                    for k,a,b in cut_underpasses(paths,depths,.018,max_gap=.035,groups=groups):
                        line([a,b],self.colors['plat'] if k<len(knot_paths) else self.colors['basis'],self.strand_width)
            else:
                for paths in face_paths.values():
                    for path in paths:line(path,self.colors['plat'],self.strand_width)
        else:
            from jonesrec.visualization.box._parallel_layout import cut_underpasses
            layout=self.parallel_layout
            color=self.colors[layout['copy_role']]
            ypaths,ydepths=basis_net_paths(self._data,layout['baseline'])
            roles=layout['edge_roles']+[['basis']*(len(path)-1) for path in ypaths]
            # Keep white crossing gaps visible at the exported stroke width.
            gap=max(layout['width']*.40,1.1*self.strand_width/(s*self.enlargement))
            pieces=cut_underpasses(layout['paths']+ypaths,layout['depths']+ydepths,gap,
                                  max_gap=max(2*layout['width'],2*gap),edge_roles=roles)
            for role,a,b in pieces:line([a,b],self.colors[role],self.strand_width)
            for path in layout['mirrors']:line(path,self.colors['plat'],self.strand_width)
            for path in layout['mirrorcopies']:line(path,color,self.strand_width)
            text(12,202,'Knot reference; '+('λ' if self.which=='U' else 'λ+μ')+' insertion; γ basis copies. Gaps mark underpasses.',2.6,'#697b8e')
        text(12,190,'Cut solid boundaries; fold blue dashed lines. Fold mirror panels onto the flat top flaps.',3)
        glue='Glue matching letters.' if self.face_labels else 'Glue matching edges.'
        text(12,196,glue+' The dark segments on the end faces close the knot.',3)
        if self.which=='knot':
            footer=('γ: under boundary strands on Front/Back; over the closing strands on the end faces. Gaps mark underpasses.'
                    if self._data['basis'] else 'The peripheral insertions lie inside the collar and are shown in the interactive 3D model.')
            text(12,202,footer,2.7,'#697b8e')
        # A measured ruler catches accidental fit-to-page printer scaling.
        x0=230;y0=202
        out.append({'kind':'path','points':[(x0,y0),(x0+50,y0)],'color':'#273444','width':.25,'dash':None,'fill':None})
        ruler=f'{50*self.enlargement*print_scale:g} mm'
        text(x0+25,y0-2,ruler,2.5,anchor='middle')
        factor=self.enlargement
        if factor!=1:
            for item in out:
                if 'point' in item:item['point']=tuple(factor*v for v in item['point'])
                if 'points' in item:item['points']=[tuple(factor*v for v in p) for p in item['points']]
                if item['kind']=='text':item['size']*=min(factor,2.)
                if item.get('dash'):item['dash']=[factor*v for v in item['dash']]
        return out
    def svg(self):
        out=['<svg xmlns="http://www.w3.org/2000/svg" width="297mm" height="210mm" viewBox="0 0 297 210" style="font-family:Arial,sans-serif">',
             '<rect width="297" height="210" fill="white"/>']
        for p in self.primitives():
            if p['kind']=='path':
                path=' '.join(('M' if i==0 else 'L')+f'{x:.5f},{y:.5f}' for i,(x,y) in enumerate(p['points']))
                dash='' if not p['dash'] else ' stroke-dasharray="'+' '.join(map(str,p['dash']))+'"'
                out.append(f'<path d="{path}" fill="{p["fill"] or "none"}" stroke="{p["color"]}" stroke-width="{p["width"]}"{dash}/>')
            elif p['kind']=='circle':
                x,y=p['point'];out.append(f'<circle cx="{x}" cy="{y}" r="{p["radius"]}" fill="{p["fill"]}" stroke="{p["color"]}" stroke-width="{p["width"]}"/>')
            else:
                x,y=p['point'];out.append(f'<text x="{x}" y="{y}" font-size="{p["size"]}" fill="{p["color"]}" text-anchor="{p["anchor"]}">{html.escape(p["text"])}</text>')
        result=''.join(out)+'</svg>'
        if self.enlargement!=1:
            w,h=self.page_size
            result=result.replace('width="297mm" height="210mm" viewBox="0 0 297 210"',f'width="{w:g}mm" height="{h:g}mm" viewBox="0 0 {w:g} {h:g}"').replace('<rect width="297" height="210"',f'<rect width="{w:g}" height="{h:g}"')
        return result
    def _repr_svg_(self):
        return self.svg() if self.format=='svg' else None

    def _raster(self, format, dpi=None):
        from matplotlib.figure import Figure
        from matplotlib.backends.backend_agg import FigureCanvasAgg
        from matplotlib.patches import Polygon, Circle
        w,h=self.page_size
        fig=Figure(figsize=(w/25.4,h/25.4),dpi=dpi or self.dpi,facecolor='white')
        FigureCanvasAgg(fig)
        ax=fig.add_axes([0,0,1,1],xlim=(0,w),ylim=(h,0));ax.set_axis_off()
        for p in self.primitives():
            color=p['color'];width=p.get('width',0)*72/25.4
            if p['kind']=='text':
                x,y=p['point']
                ax.text(x,y,p['text'],fontsize=p['size']*72/25.4,color=color,
                        ha={'start':'left','middle':'center','end':'right'}[p['anchor']],va='baseline')
            else:
                options=dict(edgecolor=color,facecolor=p.get('fill') or 'none',linewidth=width)
                if p.get('dash'):options['linestyle']=(0,[v*72/25.4 for v in p['dash']])
                patch=(Circle(p['point'],p['radius'],**options) if p['kind']=='circle'
                       else Polygon(p['points'],closed=bool(p.get('fill')),**options))
                ax.add_patch(patch)
        output=io.BytesIO()
        fig.savefig(output,format=format,dpi=dpi or self.dpi,facecolor='white')
        return output.getvalue()

    def _repr_png_(self):
        return self._raster('png') if self.format=='png' else None

    def _repr_jpeg_(self):
        return self._raster('jpeg') if self.format=='jpeg' else None

    def _repr_html_(self):
        if self.format=='svg':return self.svg()
        if self.format=='pdf':
            output=io.BytesIO();self._pdf(output,self.paper)
            data=base64.b64encode(output.getvalue()).decode('ascii')
            name=f"{self._data['knot']}_{self.which}_y{len(self._data['basis'])}_{self.paper}.pdf"
            return (f'<a download="{html.escape(name,quote=True)}" href="data:application/pdf;base64,{data}">'
                    f'Download box net PDF ({self.paper.upper()}, landscape)</a>')
        data=base64.b64encode(self._raster(self.format)).decode('ascii')
        return f'<img alt="Box net" style="max-width:100%;height:auto" src="data:image/{self.format};base64,{data}">'

    def _rich_repr_(self,display_manager,**kwargs):
        if display_manager.types.OutputHtml in display_manager.supported_output():
            return display_manager.types.OutputHtml(self._repr_html_())

    def save(self,path,*,paper=None,dpi=None):
        """Save SVG, PNG, JPEG, or a fitted landscape PDF (A4 or letter)."""
        path=Path(path).expanduser()
        suffix=path.suffix.lower()
        if suffix=='.svg':path.write_text(self.svg());return path
        if suffix in ('.png','.jpg','.jpeg'):
            path.write_bytes(self._raster('png' if suffix=='.png' else 'jpeg',dpi));return path
        if suffix!='.pdf':raise ValueError('Save the net as .svg, .png, .jpeg, or .pdf.')
        self._pdf(str(path),paper or self.paper)
        return path

    def _pdf(self,target,paper):
        paper=str(paper).lower()
        if paper not in ('a4','letter'):raise ValueError("paper must be 'A4' or 'letter'.")
        try:
            from reportlab.pdfgen.canvas import Canvas
            from reportlab.lib.colors import HexColor
            from reportlab.lib.units import mm
        except ImportError as exc:
            raise ImportError('PDF export requires reportlab; install jonesrec[diagrams].') from exc
        width,height=(297.,210.) if paper=='a4' else (279.4,215.9)
        factor=min(width/self.page_size[0],height/self.page_size[1])
        ox=(width-self.page_size[0]*factor)/2;oy=(height-self.page_size[1]*factor)/2
        c=Canvas(target,pagesize=(width*mm,height*mm));c.setTitle(f"{self._data['knot']} Le box net")
        c.translate(ox*mm,oy*mm);c.scale(factor,factor)
        for p in self.primitives(print_scale=factor):
            c.setStrokeColor(HexColor(p['color'] if p['color']!='none' else '#ffffff'))
            if p['kind']=='text':
                c.setFillColor(HexColor(p['color']));c.setFont('Helvetica',p['size']*mm);x,y=p['point']
                method={'middle':c.drawCentredString,'end':c.drawRightString}.get(p['anchor'],c.drawString)
                method(x*mm,(self.page_size[1]-y)*mm,p['text'])
            else:
                c.setLineWidth(p['width']*mm);c.setDash([v*mm for v in (p.get('dash') or [])])
                if p.get('fill'):c.setFillColor(HexColor(p['fill']))
                if p['kind']=='circle':
                    x,y=p['point'];c.circle(x*mm,(self.page_size[1]-y)*mm,p['radius']*mm,stroke=1,fill=bool(p['fill']))
                else:
                    q=c.beginPath()
                    for i,(x,y) in enumerate(p['points']):
                        (q.moveTo if i==0 else q.lineTo)(x*mm,(self.page_size[1]-y)*mm)
                    c.drawPath(q,stroke=p['color']!='none',fill=bool(p['fill']))
        c.showPage();c.save()
