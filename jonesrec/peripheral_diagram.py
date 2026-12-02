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

    def _diagrams(self, timeout=None, colors=None):
        return self.knot.plot_diagrams(basis=self.index, colors=colors, timeout=timeout)

    def box_net(self, *, format="svg", paper="A4", dpi=150, scale=25, colors=None, face_labels=False, timeout=None):
        """Display a net; face names and seam letters require face_labels=True.

        SVG/PNG/JPEG display inline; PDF provides an A4/letter download link.
        """
        self.knot._require_box_model('box_net',timeout=timeout)
        return self._diagrams(timeout,colors=colors).net(which=self.side, scale=scale, format=format, paper=paper, dpi=dpi, face_labels=face_labels)

    def plot3D(self, *, colors=None, timeout=None):
        """Return the interactive 3D pipe model with the knot as reference."""
        self.knot._require_box_model('plot3D',timeout=timeout)
        return self._diagrams(timeout,colors=colors).interactive(self.side)

    def meridian_comparison(self, **options):
        """Retired. Use diagram(enhanced=False).plot(colors=...)."""
        raise NotImplementedError("meridian_comparison is retired. Use diagram(enhanced=False).plot(colors={'meridian': 'green'}).")

    def enhance(self, *, max_states=3113, max_extra_crossings=2, pickup=True,
                timeout=None, verbose=False):
        """Simplify the shared longitude relative to its first certified γ cut."""
        from .peripheral_family import enhance,PeripheralFamily,named_binding
        from ._cache import ArtifactCache,digest
        binding=named_binding(self.knot,max_states=max_states,
            max_extra_crossings=max_extra_crossings,pickup=pickup)
        key=digest(binding)
        if not hasattr(self.knot,'_enhanced_peripheral_families'):self.knot._enhanced_peripheral_families={}
        memory=self.knot._enhanced_peripheral_families
        if key not in memory:
            def compute():
                data=self._diagrams(timeout).data
                context={'name':self.knot.name,'presentation':data['presentation']}
                return enhance(context,database=self.knot.operator_db,max_states=max_states,
                    max_extra_crossings=max_extra_crossings,pickup=pickup,
                    timeout=timeout,verbose=verbose).design
            design=ArtifactCache(self.knot.operator_db).compute('NAMED_PERIPHERAL_FAMILY',binding,compute)
            memory[key]=PeripheralFamily(design,self.knot.name,self.knot.operator_db)
        if not hasattr(self,'_enhanced_words'):self._enhanced_words={}
        if key not in self._enhanced_words:self._enhanced_words[key]=memory[key].diagram(self.side,self.index)
        return self._enhanced_words[key]

    def split(self, *, enhanced=True, timeout=None):
        """The exact word used by production, cut above the γ insertion slot."""
        if enhanced:return self.enhance(timeout=timeout).split()
        self.knot._require_box_model('split',timeout=timeout)
        from . import _backend
        from .morse_diagram import MorseSplit
        record=_backend.call('peripheral_split',{'geometry':self._diagrams(timeout).data,
                                                'side':self.side,'enhanced':False},timeout=timeout)
        return MorseSplit(record,title=repr(self),power=self.index)

    def diagram(self, *, enhanced=None, timeout=None, verbose=False):
        """An enhanced shared-family word, or the original marked graph.

        enhanced=False explicitly requests the original connectivity graph.
        Named knots default to the enhanced family consumed by production.
        """
        if enhanced is None:enhanced=self.knot._descriptor['type']=='name'
        if not isinstance(enhanced,bool):raise TypeError('enhanced must be True or False.')
        if enhanced:return self.enhance(timeout=timeout,verbose=verbose)
        if self._connectivity is None:
            from . import _backend
            from .connectivity import ConnectivityDiagram
            data=self._diagrams(timeout).data
            spec=_backend.call('peripheral_connectivity',{'geometry':data,'side':self.side},
                               timeout=timeout,verbose=verbose)
            spec['peripheral_context']={'name':self.knot.name,'presentation':data['presentation'],
                                        'side':self.side,'power':self.index}
            self._connectivity=ConnectivityDiagram(spec,title=repr(self),database=self.knot.operator_db)
        return self._connectivity

    def plot(self, *, figsize=None, **options):
        """Plot using the existing diagram renderer."""
        if 'highlight_meridian' in options:
            raise NotImplementedError("highlight_meridian is retired. Use diagram(enhanced=False).plot(colors={'meridian': 'green'}).")
        if figsize is not None:options['figsize']=figsize
        return self.diagram().plot(**options)
