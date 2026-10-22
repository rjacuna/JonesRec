"""A peripheral insertion and its basis copies, before any evaluation."""


class PeripheralDiagram:
    """One longitude or longitude-plus-meridian diagram acting on γ^index."""
    def __init__(self, knot, side, index):
        self.knot, self.side, self.index = knot, side, index
        self._connectivity = None
        self._enhanced = None

    def __repr__(self):
        label = 'longitude' if self.side == 'U' else 'longitude + meridian'
        return f'{self.knot.name}: {label} with {self.index} '+('copy' if self.index==1 else 'copies')+' of γ'

    def _diagrams(self, timeout=None):
        return self.knot.plot_diagrams(basis=self.index, timeout=timeout)

    def box_net(self, *, format="svg", paper="A4", dpi=150, scale=25, timeout=None):
        """Display SVG/PNG/JPEG inline, or a PDF download link on A4/letter paper."""
        self.knot._require_box_model('box_net',timeout=timeout)
        return self._diagrams(timeout).net(which=self.side, scale=scale, format=format, paper=paper, dpi=dpi)

    def plot3D(self, *, timeout=None):
        """Return the interactive 3D pipe model with the knot as reference."""
        self.knot._require_box_model('plot3D',timeout=timeout)
        return self._diagrams(timeout).interactive(self.side)

    def split(self, *, timeout=None):
        """Return the production Morse split; call .plot() to draw its halves."""
        self.knot._require_box_model('split',timeout=timeout)
        if not hasattr(self,'_split'):
            from . import _backend
            from .morse_diagram import MorseSplit
            record=_backend.call('peripheral_split',{'geometry':self._diagrams(timeout).data,
                                                    'side':self.side},timeout=timeout)
            self._split=MorseSplit(record,title=repr(self),power=self.index)
        return self._split

    def diagram(self, *, enhanced=None, timeout=None, verbose=False):
        """Return the insertion graph, using durable enhanced results for named knots.

        enhanced=False explicitly requests the original graph. For named knots
        the default is enhanced=True; an existing database result is read first.
        """
        from ._diagram_cache import ArtifactCache,named_binding,record,restore
        binding=named_binding(self.knot,self.side,self.index)
        if enhanced is None:enhanced=binding is not None
        if not isinstance(enhanced,bool):raise TypeError('enhanced must be True or False.')
        cache=ArtifactCache(self.knot.operator_db)
        if enhanced:
            if self._enhanced is not None:return self._enhanced
            if binding is not None:
                stored=cache.get('PERIPHERAL_ENHANCED',binding)
                if stored is not None:
                    self._enhanced=restore(stored,title=repr(self)+' (enhanced)',database=self.knot.operator_db)
                    return self._enhanced
        if self._connectivity is None:
            from . import _backend
            from .connectivity import ConnectivityDiagram
            spec = _backend.call('peripheral_connectivity', {
                'geometry': self._diagrams(timeout).data, 'side': self.side,
            }, timeout=timeout, verbose=verbose)
            self._connectivity = ConnectivityDiagram(spec, title=repr(self),database=self.knot.operator_db)
        if not enhanced:return self._connectivity
        def compute():
            return record(self._connectivity.enhance(timeout=timeout,verbose=verbose))
        stored=(cache.compute('PERIPHERAL_ENHANCED',binding,compute)
                if binding is not None else compute())
        self._enhanced=restore(stored,title=repr(self)+' (enhanced)',database=self.knot.operator_db)
        return self._enhanced

    def plot(self, **options):
        """Plot the default diagram; named knots use their cached enhancement."""
        return self.diagram().plot(**options)
