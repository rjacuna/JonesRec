"""Relative tangles: simplify a marked region while fixing its boundary."""
from copy import deepcopy
from . import _backend


class Tangle:
    def __init__(self, diagram, *, movable=None):
        from .connectivity import ConnectivityDiagram
        if not isinstance(diagram,ConnectivityDiagram):raise TypeError('Tangle expects a Diagram; use Tangle.from_morse for a word.')
        self._diagram=diagram;self._movable=movable;self._word=None;self._result=None

    @classmethod
    def from_morse(cls, word, *, start=0, stop=None, database=None):
        """Select an interval of a two-puncture ambient Morse word.

        The input and output ports of the interval are fixed during simplify.
        Positions use the production cup/cap and one-based crossing convention.
        """
        obj=cls.__new__(cls);obj._diagram=None;obj._movable=None
        obj._word=deepcopy(list(word));obj._start=start;obj._stop=len(word) if stop is None else stop
        obj._database=database;obj._result=None
        return obj

    @property
    def diagram(self):
        if self._diagram is None:raise TypeError('This is an open Morse tangle; use instructions or plot().')
        return self._diagram

    @property
    def instructions(self):
        if self._word is None:raise TypeError('This tangle is stored as a marked graph.')
        return deepcopy(self._result['instructions'] if self._result else self._word[self._start:self._stop])

    def fusion_tree(self):
        """Draw the fusion diagram of a Morse tangle, including after simplification."""
        from jonesrec.visualization.slides._fusion_tree_word import FusionTreeWord
        instructions = self.instructions
        prefix = FusionTreeWord(self._word[:self._start])
        cut = next((i for i, event in enumerate(instructions) if event[0] == 'block_loop'), None)
        return FusionTreeWord(instructions, input_colors=prefix.output_colors, cut=cut)

    def fusion_moments(self, *, color, channel, timeout=None):
        """Contract both sides of the marked cut into a polynomial in w.

        The punctures have color `color` and total color `channel`. The
        coefficient of w^e is the contribution of block channel e, with
        relative framing restored. Replace w^e by the loop character at e
        raised to the desired insertion power.
        """
        from sage.all import PolynomialRing, QQ
        from ._algebra import read_expression
        from .api import integer
        color = integer(color, 'puncture color')
        channel = integer(channel, 'total color')
        if channel%2 or channel>2*color:
            raise ValueError('Total color must be even and at most twice the puncture color.')
        raw = _backend.call('morse_fusion_moments', {'instructions':self.instructions,
            'framing_shift':self.framing_shift, 'color':color, 'channel':channel}, timeout=timeout)
        field = PolynomialRing(QQ, 't').fraction_field()
        return PolynomialRing(field, 'w')({int(e): read_expression(c, {'A':field.gen()}, field)
                                          for e,c in raw.items()})

    @property
    def framing_shift(self):
        """Exponent k of (-t^3)^k multiplying the simplified Morse word."""
        if self._word is None:raise TypeError('For a marked graph, read its retained factor.')
        return self._result['framing_shift'] if self._result else 0

    @property
    def certificate(self):
        if self._result is not None:return deepcopy(self._result)
        return deepcopy(self._diagram.enhancement_details) if self._diagram is not None else None

    def simplify(self, *, max_states=3113, max_extra_crossings=2, pickup=True,
                 timeout=None, verbose=False, preserve_cut=False):
        """Simplify relative to the boundary, retaining framing and components.

        preserve_cut=True simplifies both sides of a block_loop separately,
        returning the complete word with the insertion cut preserved.
        """
        if preserve_cut and (self._word is None or self._start!=0 or self._stop!=len(self._word)):
            raise ValueError('preserve_cut requires a complete marked Morse word.')
        if self._diagram is not None:
            result=self._diagram._enhance_graph(method='tangle',movable=self._movable,
                max_states=max_states,max_extra_crossings=max_extra_crossings,pickup=pickup,
                timeout=timeout,verbose=verbose)
            return Tangle(result,movable=self._movable)
        from ._cache import ArtifactCache,digest,implementation
        payload={'word':self._word,'start':self._start,'stop':self._stop,
                 'max_states':max_states,'max_extra_crossings':max_extra_crossings,'pickup':pickup}
        if preserve_cut:payload['preserve_cut']=True
        cache=ArtifactCache(self._database or _backend.root()/'out/jonesrec_ops.sqlite')
        binding={'schema':'open-morse-tangle-v1','input':digest(payload),
                 'implementation':implementation('UV')}
        result=cache.compute('TANGLE',binding,
            lambda:_backend.call('simplify_morse_tangle',payload,timeout=timeout,verbose=verbose))
        obj=Tangle.from_morse(self._word,start=self._start,stop=self._stop,database=self._database)
        obj._result=result;return obj

    def __repr__(self):
        if self._word is not None:return f'Tangle ({len(self.instructions)} Morse operations, fixed boundary)'
        return f'Tangle ({len(self._diagram.spec["order"])} crossings, fixed boundary)'
