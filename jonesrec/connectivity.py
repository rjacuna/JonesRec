"""Planar drawings of four-valent, marked crossing connectivity records."""
from copy import deepcopy
import gzip
import io
import json
from pathlib import Path


class ConnectivityDiagram:
    """Draw a stored ``edges/loops/factor/order`` record without simplifying it.

    ``edges`` contains ``[vertex, port, vertex, port, winding0, winding1]``
    rows. Ports are the production crossing convention, numbered 0 through 3.
    Winding and framing data are preserved by :meth:`export`; the drawing
    displays the planar crossing graph, with gaps at underpasses.
    """

    def __init__(self, spec, *, title='Connectivity diagram', database=None):
        self._spec = deepcopy(spec)
        self.title = str(title)
        self._layout = None
        self._enhanced = None
        self._enhancement = None
        self._database = database
        self._spec.setdefault('loops', [])
        self._spec.setdefault('factor', [[0,0,0,0,1]])
        edges = self._spec['edges']
        ports = {}
        for row in edges:
            if len(row) != 6:
                raise ValueError('Each edge row must have six entries.')
            v, h, u, k, _, _ = row
            if h not in range(4) or k not in range(4) or (v, h) in ports:
                raise ValueError('Ports must be unique and numbered 0 through 3.')
            ports[v, h] = (u, k)
        labels = set(v for v, h in ports)
        if set(ports) != {(v, h) for v in labels for h in range(4)}:
            raise ValueError('Every crossing needs all four ports.')
        if any(ports.get(other) != port for port, other in ports.items()):
            raise ValueError('Connectivity must pair ports reciprocally.')
        order = self._spec.get('order', sorted(labels))
        if len(order) != len(labels) or set(order) != labels:
            raise ValueError('The processing order must contain every crossing exactly once.')
        self._spec['order'] = list(order)
        if 'component_roles' in self._spec:
            roles={(v,h):role for v,h,role in self._spec['component_roles']}
            if len(roles)!=len(self._spec['component_roles']) or any(not isinstance(role,str) for role in roles.values()):
                raise ValueError('Each component role must be a string on a unique port.')
            if set(roles)!=set(ports) or any(roles[h]!=roles[k] for h,k in ports.items()):
                raise ValueError('Component roles must match both ends of every edge.')
            if any(roles[v,h]!=roles[v,(h+2)%4] for v,h in ports):
                raise ValueError('Opposite crossing ports must belong to the same component.')
        if 'strand_coloring' in self._spec:
            from jonesrec.visualization.planar._strand_layout import validate_coloring
            validate_coloring(self._spec['strand_coloring'],ports)

    @classmethod
    def from_file(cls, path, *, side=None, power=0, title=None):
        """Read a spec, an exported diagram, or a selected plan in a family."""
        path = Path(path)
        raw = path.read_bytes()
        data = json.loads(gzip.decompress(raw) if path.suffix == '.gz' else raw)
        if 'plans' in data:
            if side is None:
                raise ValueError('Choose side="U" or side="V" for a saved family.')
            matches = [p for p in data['plans'] if p['side'] == side and p['power'] == power]
            if len(matches) != 1:
                raise ValueError(f'No unique saved {side} plan at power {power}.')
            spec = matches[0]['spec']
        else:
            spec = data.get('marked_spec', data.get('spec', data))
        result=cls(spec, title=title or path.stem)
        result._enhancement=deepcopy(data.get('enhancement'))
        return result

    @property
    def spec(self):
        return deepcopy(self._spec)

    @property
    def enhancement_details(self):
        """The recorded simplifications and verified local search, if enhanced."""
        return deepcopy(self._enhancement)

    def tangle(self, *, movable=None):
        """Regard this graph as a tangle relative to its unselected exterior."""
        from .tangle import Tangle
        return Tangle(self,movable=movable)

    def enhance(self, *, method='production', movable=None, **options):
        """Enhance the peripheral family, or simplify a standalone marked graph.

        Use ``diagram.tangle().simplify()`` for relative Reidemeister search.
        ``method='tangle'`` remains a compatibility spelling.
        """
        context=self._spec.get('peripheral_context')
        if context is not None and method=='production':
            from .peripheral_family import enhance
            from ._cache import digest
            key=digest(options)
            if not hasattr(self,'_family_results'):self._family_results={}
            if key not in self._family_results:
                self._family_results[key]=enhance(context,database=self._database,**options).diagram(
                    context['side'],context['power'])
            return self._family_results[key]
        if method=='tangle':
            return self.tangle(movable=movable).simplify(**options).diagram
        return self._enhance_graph(method=method,movable=movable,**options)

    def _enhance_graph(self, *, method='production', movable=None, max_states=3113,
                max_extra_crossings=2, pickup=True,
                timeout=None, verbose=False):
        """Return the enhanced graph selected by the production code.

        Uses production preparation and enhanced_certification.select_plan,
        including its bounded probes of alternative processing orders.
        The source object is retained. Completed results are stored in the
        operator database and reused across objects and notebook sessions.

        ``method='tangle'`` searches marked R-I/R-II/R-III moves, including
        intermediate diagrams that do not immediately improve the objective.
        ``movable`` selects crossing labels; the remaining crossings and
        exterior edges are fixed. Omit it to simplify the whole punctured
        diagram. ``max_states`` bounds stored search states (default 3113);
        ``max_extra_crossings`` bounds temporary R-II insertions (use zero for level search).
        ``pickup=True`` also reroutes whole overpassing and underpassing
        strands using Spherogram, inside checked unpunctured disks.
        Closed components and
        framing corrections are retained, with a replayable move record.
        """
        if 'strand_coloring' in self._spec:
            if method!='tangle':
                raise ValueError("Use method='tangle' to retain strand color boundaries during simplification.")
            from jonesrec.visualization.planar._strand_layout import simplify_colored
            from ._cache import digest
            key=digest(dict(movable=None if movable is None else sorted(movable),
                max_states=max_states,max_extra_crossings=max_extra_crossings,pickup=pickup))
            if not hasattr(self,'_colored_results'):self._colored_results={}
            if key not in self._colored_results:
                self._colored_results[key]=simplify_colored(self,movable=movable,max_states=max_states,
                    max_extra_crossings=max_extra_crossings,pickup=pickup,
                    timeout=timeout,verbose=verbose)
            return self._colored_results[key]
        if method == 'tangle':
            from . import _backend
            from jonesrec.visualization._diagram_cache import ArtifactCache, restore
            from ._cache import digest
            import operator
            if isinstance(max_states, bool) or max_states < 1:
                raise ValueError('max_states must be a positive integer.')
            max_states = operator.index(max_states)
            if isinstance(max_extra_crossings, bool) or max_extra_crossings < 0:
                raise ValueError('max_extra_crossings must be a nonnegative integer.')
            max_extra_crossings = operator.index(max_extra_crossings)
            if not isinstance(pickup, bool):
                raise ValueError('pickup must be True or False.')
            selected = None if movable is None else sorted({operator.index(v) for v in movable})
            receipt = (self._enhancement or {}).get('relative_tangle')
            same_region = receipt and ((selected is None and receipt.get('all_crossings'))
                                       or selected == receipt['boundary']['movable'])
            if (same_region and receipt.get('schema') == 'relative-tangle-v3'
                    and receipt['max_states'] >= max_states
                    and receipt['max_extra_crossings'] >= max_extra_crossings
                    and receipt.get('pickup',False) == pickup):
                return self
            source = self._enhancement['source_spec'] if same_region else self.spec
            request = {'spec': source, 'movable': selected, 'max_states': max_states,
                       'max_extra_crossings': max_extra_crossings, 'pickup': pickup}
            binding = {'schema': 'relative-tangle-v3', 'request_sha256': digest(request)}
            database = self._database or _backend.root()/'out/jonesrec_ops.sqlite'
            result = ArtifactCache(database).compute('DIAGRAM_TANGLE', binding,
                lambda: _backend.call('enhance_tangle', request, timeout=timeout, verbose=verbose))
            return restore(result, title=self.title+' (tangle enhanced)', database=database)
        if method != 'production':
            raise ValueError("Choose method='production' or method='tangle'.")
        if movable is not None:
            raise ValueError("movable requires method='tangle'.")
        if self._enhancement is not None:return self
        if self._enhanced is None:
            from . import _backend
            from jonesrec.visualization._diagram_cache import ArtifactCache, enhancement_binding, restore
            database=self._database or _backend.root()/'out/jonesrec_ops.sqlite'
            cache=ArtifactCache(database)
            result=cache.compute('DIAGRAM_ENHANCED',enhancement_binding(self.spec),
                lambda:_backend.call('enhance_connectivity',{'spec':self.spec},
                                     timeout=timeout,verbose=verbose))
            self._enhanced=restore(result,title=self.title+' (enhanced)',database=database)
        return self._enhanced

    def __repr__(self):
        return f'Diagram ({len(self._spec["order"])} crossings)'

    def morse(self):
        """Sweep this planar drawing into a cup/crossing/cap word."""
        from .morse_comparison import MorseDiagram
        return MorseDiagram(self)

    def layout(self):
        """Compute and cache an orthogonal layout using Spherogram."""
        if self._layout is None:
            from spherogram import Crossing, Link
            from spherogram.links.links_base import Strand
            roles={(v,h):role for v,h,role in self._spec.get('component_roles',[])}
            class MarkedCrossing(Crossing):
                def __init__(self, label):
                    super().__init__(label)
                    self.port_rotation=0

                def rotate(self, amount):
                    super().rotate(amount)
                    self.port_rotation=(self.port_rotation+amount)%4

            vertices = {v: MarkedCrossing(v) for v in self._spec['order']}
            for v, h, u, k, _, _ in self._spec['edges']:
                vertices[v][h] = vertices[u][k]
            points, arrows, crossings, arrow_roles = [], [], [], []
            colored_segments=[];crossing_roles={}
            punctures=[]
            weights={(v,h):(a,b) for v,h,u,k,a,b in self._spec['edges']}
            offset = 0
            if vertices:
                # Separate planar components need separate exterior faces.
                link=Link(list(vertices.values()))
                weights={(v,h):weights[v,(h+c.port_rotation)%4]
                         for v,c in vertices.items() for h in range(4)}
                for component in link.split_link_diagram():
                    from jonesrec.visualization.planar._punctured_layout import marked_layout,reserve_puncture_squares
                    layout,dots=marked_layout(component,weights)
                    p, a, c = layout.plink_data()
                    p,dots=reserve_puncture_squares(p,dots)
                    strands,_=layout.break_into_arrows()
                    if 'strand_coloring' in self._spec:
                        from jonesrec.visualization.planar._strand_layout import colored_layout
                        native_ports={(v,h):(u,k) for v,h,u,k,_,_ in self._spec['edges']}
                        rotations={v:crossing.port_rotation for v,crossing in vertices.items()}
                        segments,inks=colored_layout(p,a,c,strands,self._spec['strand_coloring'],native_ports,rotations)
                        colored_segments.extend([[[x+offset,y] for x,y in (s,t)]+[role] for s,t,role in segments])
                        crossing_roles.update(inks)
                    for strand in strands:
                        cursor=strand[0]
                        seen=set()
                        while isinstance(cursor.crossing,Strand):
                            if cursor in seen:raise ValueError('No crossing found on an arrow.')
                            seen.add(cursor);cursor=cursor.next()
                        arrow_roles.append(roles.get((cursor.crossing.label,(cursor.strand_index+vertices[cursor.crossing.label].port_rotation)%4)))
                    p0, a0 = len(points), len(arrows)
                    points.extend([[x+offset, y] for x, y in p])
                    arrows.extend([[i+p0, j+p0] for i, j in a])
                    crossings.extend([[i+a0, j+a0, virtual, label] for i, j, virtual, label in c])
                    punctures.extend(dict(dot,point=[dot['point'][0]+offset,dot['point'][1]],
                        keepout=[dot['keepout'][0]+offset,dot['keepout'][1],dot['keepout'][2]+offset,dot['keepout'][3]])
                                     for dot in dots)
                    offset += max(x for x, y in p) + 40
            if {c[3] for c in crossings} != set(vertices) or len(crossings) != len(vertices):
                raise ValueError('Layout lost or duplicated a stored crossing.')
            self._layout = dict(points=points, arrows=arrows, crossings=crossings,
                                arrow_roles=arrow_roles,punctures=punctures)
            if 'strand_coloring' in self._spec:
                self._layout.update(colored_segments=colored_segments,crossing_roles=crossing_roles)
        return deepcopy(self._layout)

    def plot(self, *, indexed=False, figsize=(12, 12), colors=None,
             dpi=150, min_clearance=3, linewidth=1.2, reference_width=2.0):
        """Draw with checked pixel clearance, enlarging the canvas if needed.

        ``linewidth`` is measured in points; ``reference_width`` multiplies it
        for reference-knot strands (default 2). ``colors`` maps longitude, longitude_plus_meridian, gamma, knot, or
        puncture to any opaque Matplotlib color. The returned figure carries
        its pixel checks in ``figure.jonesrec_rendering``.
        """
        from matplotlib.figure import Figure
        from matplotlib.backends.backend_agg import FigureCanvasAgg
        from matplotlib.collections import LineCollection
        from matplotlib.patches import Circle
        from jonesrec.visualization._colors import resolve_colors
        from jonesrec.visualization._rendering import positive,fit_planar,check_crossings,fit_puncture_labels
        palette=resolve_colors(colors);dpi=positive(dpi,'dpi')
        min_clearance=positive(min_clearance,'min_clearance')
        linewidth=positive(linewidth,'linewidth');reference_width=positive(reference_width,'reference_width')
        layout=self.layout();points,arrows,crossings=(layout[k] for k in ('points','arrows','crossings'))
        fig=Figure(figsize=figsize,dpi=dpi);FigureCanvasAgg(fig)
        ax=fig.add_axes([.04,.08,.92,.82])
        def role_color(role):return palette.get((role or 'plat').split(':')[0],palette['plat'])
        arrow_colors=[role_color(role) for role in layout['arrow_roles']]
        def role_width(role):
            return linewidth*(reference_width if (role or 'plat').split(':')[0] in ('plat','puncture 1','puncture 2') else 1)
        arrow_widths=[role_width(role) for role in layout['arrow_roles']]
        stroke=max(arrow_widths,default=linewidth)
        if 'colored_segments' in layout:
            segments=layout['colored_segments']
            ax.add_collection(LineCollection([(a,b) for a,b,r in segments],
                colors=[role_color(r) for a,b,r in segments],
                linewidths=[role_width(r) for a,b,r in segments],zorder=1))
        else:
            ax.add_collection(LineCollection([(points[a],points[b]) for a,b in arrows],colors=arrow_colors,linewidths=arrow_widths,zorder=1))
        right=max((p[0] for p in points),default=0)
        for i,winding in enumerate(self._spec.get('loops',[])):
            center=(right+40+35*i,25);roles=self._spec.get('loop_roles',[])
            color=role_color(roles[i] if i<len(roles) else None)
            ax.add_patch(Circle(center,12,fill=False,edgecolor=color,linewidth=role_width(roles[i] if i<len(roles) else None)))
            ax.text(center[0],48,str(tuple(winding)),ha='center',fontsize=8)
        puncture_labels=[]
        for dot in layout['punctures']:
            x,y=dot['point'];ax.scatter([x],[y],s=40,c=palette['puncture'],zorder=5)
            label=ax.annotate(dot['label'],(x,y),xytext=(5,0),textcoords='offset points',
                              ha='left',va='center',color=palette['puncture'],fontsize=9,zorder=6)
            puncture_labels.append((dot,label))
        ax.autoscale();ax.margins(.025);ax.set_aspect('equal');ax.invert_yaxis();ax.axis('off')
        scale,step=fit_planar(fig,ax,points, min_clearance=min_clearance,stroke_width=stroke)
        puncture_checks=fit_puncture_labels(fig,ax,puncture_labels,arrows,points,
            stroke_width=stroke,min_clearance=min_clearance)
        if puncture_labels:
            import numpy as np
            scale=np.linalg.norm(ax.transData.transform((1,0))-ax.transData.transform((0,0)))
        white_width=stroke+2*(min_clearance+1)*72/dpi
        half_length=min(step*.38,(white_width*dpi/72+2*min_clearance)/scale)
        bridges=[];inks=[];over_widths=[];checks=[];order={v:i+1 for i,v in enumerate(self._spec['order'])}
        for under,over,virtual,label in crossings:
            if virtual:raise ValueError('Virtual crossings are not supported.')
            a,b=[points[i] for i in arrows[under]];c,d=[points[i] for i in arrows[over]]
            x=a[0] if a[0]==b[0] else c[0];y=a[1] if a[1]==b[1] else c[1]
            dx,dy=(half_length,0) if c[1]==d[1] else (0,half_length)
            over_role=layout.get('crossing_roles',{}).get(label,{}).get('over')
            bridges.append(((x-dx,y-dy),(x+dx,y+dy)))
            inks.append(role_color(over_role) if over_role is not None else arrow_colors[over])
            over_widths.append(role_width(over_role) if over_role is not None else arrow_widths[over])
            checks.append(((x,y),(dx,dy),label))
            if indexed:ax.annotate(str(order[label]),(x,y),xytext=(5,5),textcoords='offset points',fontsize=5,zorder=4)
        ax.add_collection(LineCollection(bridges,colors='white',linewidths=white_width,zorder=2,capstyle='butt'))
        ax.add_collection(LineCollection(bridges,colors=inks,linewidths=over_widths,zorder=3,capstyle='butt'))
        fig.suptitle(self.title+f'\n{len(crossings)} crossings · gaps mark underpasses',fontsize=15,y=.97)
        present={(r or 'plat').split(':')[0] for r in layout['arrow_roles']+self._spec.get('loop_roles',[])}
        if 'colored_segments' in layout:present={r.split(':')[0] for a,b,r in layout['colored_segments']}
        names={'U':'λ: longitude','V':'λ+μ: longitude + meridian','basis':'γ: basis copies','meridian':'+μ: added meridian'}
        legend=' · '.join(names[r] for r in ('U','V','meridian','basis') if r in present)
        if layout['punctures']:legend+=' · 0, 0′: punctures'
        fig.text(.5,.04,legend,ha='center',fontsize=10)
        fig.text(.5,.02,'Winding labels and framing factor are retained in the exported data.',ha='center',fontsize=8)
        report=check_crossings(fig,ax,checks,stroke_width=stroke,min_clearance=min_clearance)
        report['grid_spacing_px']=step*scale;report['colors']=palette;report['linewidth']=linewidth;report['reference_width']=reference_width
        report['punctures']=puncture_checks
        if 'crossing_roles' in layout:report['crossing_roles']=layout['crossing_roles']
        fig.jonesrec_rendering=report
        if report['failed_crossings']:raise ValueError('Crossing clearance failed for '+str(report['failed_crossings']))
        return fig

    def save(self,path,*,indexed=False,dpi=220,colors=None,min_clearance=3,figsize=(12,12),linewidth=1.2,reference_width=2.0):
        """Save at the same DPI at which the crossing visibility was checked."""
        path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
        fig=self.plot(indexed=indexed,dpi=dpi,colors=colors,min_clearance=min_clearance,figsize=figsize,linewidth=linewidth,reference_width=reference_width)
        fig.savefig(path,dpi=dpi,facecolor='white');fig.clear();return path

    def export(self, path):
        """Save the unmodified marked record together with its planar layout."""
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(dict(marked_spec=self.spec, **self.layout(),
            enhancement=self.enhancement_details,
            crossing_format=['under_arrow', 'over_arrow', 'virtual', 'stored_crossing_id']), indent=2)+'\n')
        return path

    def _repr_svg_(self):
        output = io.StringIO()
        fig = self.plot()
        fig.savefig(output, format='svg', facecolor='white')
        fig.clear()
        return output.getvalue()


Diagram = ConnectivityDiagram
