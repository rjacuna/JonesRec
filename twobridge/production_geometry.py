"""One source of polygon coordinates for geometric models and U/V production.

All constructors are parameterized by the presentation. Certificates retain
construction witnesses; no linking-number test is used as a slope proof.
This module does not claim that Python checks constitute Lean proofs.
"""
from dataclasses import dataclass
from fractions import Fraction as F

from le_geometry import knot, peripheral_with_certificate, as_curve
from slide_geometry import slide_with_certificate, xyz_with_witness, close_pair, xyz


def freeze(points):
    return tuple(tuple(map(F, point)) for point in points)


@dataclass(frozen=True)
class ProductionGeometry:
    p: int
    m: int
    core: tuple
    left: tuple
    right: tuple
    u: tuple
    v: tuple
    slide_certificate: dict
    u_certificate: dict
    v_certificate: dict

    @classmethod
    def construct(cls, p, m):
        core, _ = knot(p, m)
        left, right, slide = slide_with_certificate(p, m)
        u, _, uc = peripheral_with_certificate(core, 0)
        v, _, vc = peripheral_with_certificate(core, 1)
        result = cls(p, m, freeze(core), freeze(left), freeze(right),
                     freeze(u), freeze(v), slide, uc, vc)
        result.check_binding()
        return result

    def polygon(self, side):
        return {'left': self.left, 'right': self.right,
                'U': self.u, 'V': self.v}[side]

    def check_binding(self):
        """Check exact constructor identities, independent of any evaluator."""
        c = self.slide_certificate['construction']
        omega, (i, j), depth = list(freeze(c['omega'])), c['cut_indices'], F(c['push_depth'])
        a, aw = xyz_with_witness(omega[i:j+1], depth)
        b, bw = xyz_with_witness(omega[j:]+omega[:i+1], depth)
        if (freeze(a), aw, freeze(b), bw) != (freeze(c['left_arc']),
                [(edge,F(t)) for edge,t in c['left_subdivision']],
                freeze(c['right_arc']),[(edge,F(t)) for edge,t in c['right_subdivision']]):
            raise ValueError('slide transport witness mismatch')
        cut=c['subdivided_cut']
        planar_a=freeze([cut['p'],*cut['between'],cut['q']])
        planar_b=freeze([cut['q'],*cut['outside'],cut['p']])
        if freeze(xyz(planar_a,depth)) != freeze(a) or freeze(xyz(planar_b,depth)) != freeze(b):
            raise ValueError('subdivided cut mismatch')
        left, right = close_pair(a, b)
        if freeze(left) != self.left or freeze(right) != self.right:
            raise ValueError('slide source mismatch')
        if freeze(c['connector']) != freeze(left[-2:]):
            raise ValueError('shared connector mismatch')
        for slope, polygon, certificate in ((0,self.u,self.u_certificate),
                                            (1,self.v,self.v_certificate)):
            c = certificate['construction']
            if freeze(c['core']) != self.core or c['slope'] != slope:
                raise ValueError('peripheral core or slope mismatch')
            epsilon = F(certificate['radial_annulus']['epsilon'])
            center = tuple(map(F,certificate['radial_annulus']['center']))
            boundary = [tuple((1-epsilon)*x+epsilon*y for x,y in zip(p,center))
                        for p in self.core]
            turns = slope-certificate['initial_linking']
            bottom, top = boundary[-1], boundary[0]
            radius = bottom[0]-1
            axes = ((radius,F(0)),(F(0),radius),(-radius,F(0)),(F(0),-radius))
            helix = []
            for n in range(1,4*abs(turns)):
                x,y = axes[(n if turns>0 else -n)%4]
                helix.append((1+x,1+y,bottom[2]+F(n,4*abs(turns))*(top[2]-bottom[2])))
            if (freeze(boundary) != freeze(c['radial_boundary']) or
                freeze(helix) != freeze(c['helix_interior']) or
                F(c['radius']) != radius or tuple(map(F,c['bottom'])) != bottom or
                tuple(map(F,c['top'])) != top or
                freeze(boundary+helix) != polygon):
                raise ValueError('peripheral coordinate construction mismatch')
        if (self.u_certificate['radial_annulus'] != self.v_certificate['radial_annulus'] or
            freeze(self.u_certificate['construction']['radial_boundary']) !=
            freeze(self.v_certificate['construction']['radial_boundary'])):
            raise ValueError('U and V must use one shared radial collar')
        return True

    def compile_sources(self):
        """Compile exactly these polygons with the production framing rule."""
        from punctured_fusion import compile_morse
        from u_support import writhe
        self.check_binding()
        rank = (self.p+1)//2
        designs = {}
        for side in ('U','V','left','right'):
            polygon = self.polygon(side)
            diagram = compile_morse([polygon],horizontal_shear=F(10),loop_slice=F(1,2))
            reference = writhe(as_curve(polygon))
            designs[side] = {'diagram':diagram,
                             'framing':reference-diagram['writhes'][0],
                             'surface_writhe':reference,
                             'maximum_power':rank-1 if side in ('U','V') else 2*rank-3}
        return {'rank':rank,'designs':designs}

    def witness(self):
        def encode(value):
            if isinstance(value,F):
                return str(value)
            if isinstance(value,dict):
                return {k:encode(v) for k,v in value.items()}
            if isinstance(value,(list,tuple)):
                return [encode(v) for v in value]
            return value
        return encode({'schema':'jonesrec.shared-production-geometry.v1',
                'presentation':[self.p,self.m], 'core':self.core,
                'polygons':{side:self.polygon(side) for side in ('left','right','U','V')},
                'slide':self.slide_certificate,
                'peripheral':{'U':self.u_certificate,'V':self.v_certificate}})
