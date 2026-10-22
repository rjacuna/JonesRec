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

    def enhance(self, *, timeout=None, verbose=False):
        """Return the enhanced graph selected by the production code.

        Uses production preparation and enhanced_certification.select_plan,
        including its bounded probes of alternative processing orders.
        The source object is retained. Completed results are stored in the
        operator database and reused across objects and notebook sessions.
        """
        if self._enhancement is not None:return self
        if self._enhanced is None:
            from . import _backend
            from ._diagram_cache import ArtifactCache, enhancement_binding, restore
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
            punctures=[]
            weights={(v,h):(a,b) for v,h,u,k,a,b in self._spec['edges']}
            offset = 0
            if vertices:
                # Separate planar components need separate exterior faces.
                link=Link(list(vertices.values()))
                weights={(v,h):weights[v,(h+c.port_rotation)%4]
                         for v,c in vertices.items() for h in range(4)}
                for component in link.split_link_diagram():
                    from ._punctured_layout import marked_layout
                    layout,dots=marked_layout(component,weights)
                    p, a, c = layout.plink_data()
                    strands,_=layout.break_into_arrows()
                    for strand in strands:
                        cursor=strand[0]
                        seen=set()
                        while isinstance(cursor.crossing,Strand):
                            if cursor in seen:raise ValueError('No crossing found on an arrow.')
                            seen.add(cursor);cursor=cursor.next()
                        arrow_roles.append(roles.get((cursor.crossing.label,cursor.strand_index)))
                    p0, a0 = len(points), len(arrows)
                    points.extend([[x+offset, y] for x, y in p])
                    arrows.extend([[i+p0, j+p0] for i, j in a])
                    crossings.extend([[i+a0, j+a0, virtual, label] for i, j, virtual, label in c])
                    punctures.extend({'id':dot['id'],'point':[dot['point'][0]+offset,dot['point'][1]]}
                                     for dot in dots)
                    offset += max(x for x, y in p) + 40
            if {c[3] for c in crossings} != set(vertices) or len(crossings) != len(vertices):
                raise ValueError('Layout lost or duplicated a stored crossing.')
            self._layout = dict(points=points, arrows=arrows, crossings=crossings,
                                arrow_roles=arrow_roles,punctures=punctures)
        return deepcopy(self._layout)

    def plot(self, *, indexed=False, figsize=(12, 12)):
        """Return a Matplotlib figure; ``indexed=True`` labels processing order."""
        from matplotlib.figure import Figure
        from matplotlib.backends.backend_agg import FigureCanvasAgg
        from matplotlib.collections import LineCollection
        from matplotlib.patches import Circle
        layout = self.layout()
        points, arrows, crossings = (layout[k] for k in ('points', 'arrows', 'crossings'))
        fig = Figure(figsize=figsize)
        FigureCanvasAgg(fig)
        ax = fig.add_axes([.04, .07, .92, .84])
        from ._diagrams import COLORS
        def role_color(role):return COLORS.get((role or 'plat').split(':')[0],COLORS['plat'])
        arrow_colors=[role_color(role) for role in layout['arrow_roles']]
        ax.add_collection(LineCollection([(points[a], points[b]) for a, b in arrows],
                                        colors=arrow_colors, linewidths=1.2, zorder=1))
        bridges = [];bridge_colors=[]
        order = {v: i+1 for i, v in enumerate(self._spec['order'])}
        for under, over, virtual, label in crossings:
            if virtual:
                raise ValueError('Virtual crossings are not supported.')
            a, b = [points[i] for i in arrows[under]]
            c, d = [points[i] for i in arrows[over]]
            x = a[0] if a[0] == b[0] else c[0]
            y = a[1] if a[1] == b[1] else c[1]
            dx, dy = (3, 0) if c[1] == d[1] else (0, 3)
            bridges.append(((x-dx, y-dy), (x+dx, y+dy)))
            bridge_colors.append(arrow_colors[over])
            if indexed:
                ax.text(x+2, y-2, str(order[label]), fontsize=3, color='#9b3428', zorder=4)
        ax.add_collection(LineCollection(bridges, colors='white', linewidths=3.8, zorder=2))
        ax.add_collection(LineCollection(bridges, colors=bridge_colors, linewidths=1.2, zorder=3))
        for dot in layout['punctures']:
            x,y=dot['point']
            ax.scatter([x],[y],s=40,c='#d62728',zorder=5)
            ax.annotate(f"P{dot['id']}",(x,y),xytext=(5,5),textcoords='offset points',
                        color='#b31b1b',fontsize=9,zorder=6)
        # Stored crossing-free components must not disappear from the drawing.
        right = max((x for x, y in points), default=0)
        for i, winding in enumerate(self._spec.get('loops', [])):
            center = (right+40+35*i, 25)
            loop_roles=self._spec.get('loop_roles',[])
            color=role_color(loop_roles[i] if i<len(loop_roles) else None)
            ax.add_patch(Circle(center, 12, fill=False, edgecolor=color))
            ax.text(center[0], 48, str(tuple(winding)), ha='center', fontsize=8)
        ax.autoscale()
        ax.margins(.025)
        ax.set_aspect('equal')
        ax.invert_yaxis()
        ax.axis('off')
        fig.suptitle(self.title + f'\n{len(crossings)} crossings · gaps mark underpasses', fontsize=15, y=.97)
        present={(role or 'plat').split(':')[0] for role in layout['arrow_roles']+self._spec.get('loop_roles',[])}
        labels={'U':'Orange: longitude','V':'Purple: longitude + meridian','basis':'Teal: γ-copies'}
        legend=' · '.join(labels[role] for role in ('U','V','basis') if role in present)
        if layout['punctures']:legend+=' · Red dots: punctures P1, P2'
        fig.text(.5, .045, legend, ha='center', fontsize=10)
        fig.text(.5, .025, 'Winding labels and framing factor are retained in the exported data.', ha='center', fontsize=8)
        return fig

    def save(self, path, *, indexed=False, dpi=220):
        """Save a PNG, SVG, or another Matplotlib-supported image format."""
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        fig = self.plot(indexed=indexed)
        fig.savefig(path, dpi=dpi, facecolor='white')
        fig.clear()
        return path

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
