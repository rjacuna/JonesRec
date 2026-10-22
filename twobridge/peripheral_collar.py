"""Exact embedded radial ribbons for polygonal knots.

The certificate covers the entire annulus, including different radial depths,
not just disjointness of its two boundary curves. It is a geometric certificate
checked by Python rational arithmetic, not a claim that this module has been
translated to Lean or that a linking projection fixes a framing convention.
"""
from fractions import Fraction as F
import hashlib
import json
from math import lcm

from geometry_certificate import dot, sub

DEFAULT_CENTER = (F(3), F(1), F(1, 2))


def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2],
            u[0]*v[1]-u[1]*v[0])


def _points(points):
    out = [tuple(map(F, p)) for p in points]
    if len(out) < 3 or any(len(p) != 3 for p in out):
        raise ValueError('need a closed polygon with at least three 3D vertices')
    for i, p in enumerate(out):
        u, v = sub(out[i-1], p), sub(out[(i+1) % len(out)], p)
        if not dot(u, u) or not dot(v, v):
            raise ValueError('degenerate polygon segment')
        if cross(u, v) == (0, 0, 0) and dot(u, v) >= 0:
            raise ValueError('overlapping adjacent polygon edges')
    return out


def _local_checks(points, center):
    """Adjacent radial faces share only their prescribed radial seam.

    Noncoplanar face planes meet only along the seam's supporting line.
    Coplanar faces must occupy opposite sides of that line. In either case
    nonzero normals also make each individual radial face injective.
    """
    coplanar = 0
    for i, p in enumerate(points):
        u, v, r = sub(points[i-1], p), sub(points[(i+1) % len(points)], p), sub(center, p)
        nu, nv = cross(u, r), cross(v, r)
        if not dot(nu, nu) or not dot(nv, nv):
            raise ValueError(f'radial direction tangent to edge at vertex {i}')
        if cross(nu, nv) == (0,0,0):
            coplanar += 1
            if dot(nu, nv) >= 0:
                raise ValueError(f'adjacent radial faces overlap at vertex {i}')
    return coplanar


def _box(points):
    return tuple((min(p[k] for p in points), max(p[k] for p in points)) for k in range(3))


def _gap(a, b):
    return sum(max(0, lo-hi2, lo2-hi)**2
               for (lo, hi), (lo2, hi2) in zip(a, b))


def _integer_distance(a,b,c,d):
    """Squared segment distance as a numerator/denominator on an integer grid.

    Verify the same convex-quadratic KKT conditions as certified_d2, but
    retain homogeneous integer parameters throughout the small calculation.
    This avoids repeated Fraction normalization for large polygon audits.
    """
    u,v,w=sub(b,a),sub(d,c),sub(a,c)
    aa,bb,cc,dd,ee=dot(u,u),dot(u,v),dot(v,v),dot(u,w),dot(v,w)
    if not aa or not cc:
        raise ValueError('degenerate segment in collar distance check')
    clamp=lambda x,den:max(0,min(den,x))
    candidates=[(s*cc,clamp(ee+bb*s,cc),cc) for s in (0,1)]
    candidates += [(clamp(bb*t-dd,aa),t*aa,aa) for t in (0,1)]
    det=aa*cc-bb*bb
    if det:
        s,t=bb*ee-cc*dd,aa*ee-bb*dd
        if 0<=s<=det and 0<=t<=det:
            candidates.append((s,t,det))
    best=None
    for s,t,den in candidates:
        r=tuple(den*w[k]+s*u[k]-t*v[k] for k in range(3))
        value=dot(r,r)
        if best is None or value*best[1]**2<best[0]*den**2:
            best=(value,den,s,t,r)
    value,den,s,t,r=best
    gs,gt=dot(u,r),-dot(v,r)
    def optimal(x,g):
        return g==0 or x==0 and g>=0 or x==den and g<=0
    if not (0<=s<=den and 0<=t<=den and optimal(s,gs) and optimal(t,gt)):
        raise ValueError('integer collar distance optimality check failed')
    return value,den**2


def _separating_axis(a,b,c,d,bound2):
    """A cheap exact lower-bound witness; failure says nothing about contact.

    If projections onto n have gap g, Cauchy--Schwarz gives distance squared
    at least g*g/dot(n,n). No floating point or approximate separating axis
    can authorize skipping the checked distance calculation.
    """
    u,v,w=sub(b,a),sub(d,c),sub(c,a)
    n=cross(u,v)
    if n!=(0,0,0):
        axes=(n,cross(u,n),cross(v,n))
    else:
        axes=(u,cross(u,cross(w,u)))
    for axis in axes:
        norm2=dot(axis,axis)
        if not norm2:
            continue
        # Translate the first endpoint to zero before projecting.
        q,r,s=dot(u,axis),dot(w,axis),dot(sub(d,a),axis)
        gap=max(0,min(0,q)-max(r,s),min(r,s)-max(0,q))
        if gap and gap*gap*bound2.denominator>bound2.numerator*norm2:
            return True
    return False


class _Node:
    def __init__(self, entries):
        self.size = len(entries)
        self.box = tuple((min(e[1][k][0] for e in entries),
                          max(e[1][k][1] for e in entries)) for k in range(3))
        self.entries = entries if len(entries) <= 8 else None
        if self.entries is None:
            axis = max(range(3), key=lambda k: self.box[k][1]-self.box[k][0])
            ordered = sorted(entries, key=lambda e: sum(e[1][axis]))
            mid = len(ordered)//2
            self.left, self.right = _Node(ordered[:mid]), _Node(ordered[mid:])


def _digest(points):
    return hashlib.sha256(json.dumps([[str(x) for x in p] for p in points],
                                    separators=(',', ':')).encode()).hexdigest()


def radial_collar(points, max_epsilon=F(1, 1000), center=None):
    """Return (outer boundary, certificate) for an embedded PL annulus.

    Each face is {(1-t)*((1-s)*p[i]+s*p[i+1])+t*center:
                  0<=s<=1, 0<=t<=epsilon}.
    Pairwise edge distances bound faces at *independent* depths. A dyadic
    decrease is made only from a proved positive rational squared distance.
    A zero distance rejects a self-intersecting input instead of retrying.

    With center=None, finitely many rational centers are tried. Each bad
    noncollinear corner excludes a plane; the cubic moment curve has at most
    three intersections with that plane. Collinear nonoverlapping corners
    only exclude the supporting line. Thus 3*n+1 distinct candidates suffice.
    """
    points = _points(points)
    epsilon = F(max_epsilon)
    if not 0 < epsilon < 1:
        raise ValueError('collar width must lie strictly between zero and one')
    if center is None:
        candidates = [DEFAULT_CENTER]
        candidates += [tuple(a+b for a,b in zip(DEFAULT_CENTER,(t,t*t,t*t*t)))
                       for t in (F(1,100*(k+1)) for k in range(3*len(points)+1))]
        for candidate in candidates:
            try:
                coplanar = _local_checks(points, candidate)
            except ValueError:
                continue
            center = candidate
            break
        else:
            raise ValueError('no transverse radial center found')
    else:
        center = tuple(map(F, center))
        if len(center) != 3:
            raise ValueError('center must be three-dimensional')
        coplanar = _local_checks(points, center)
    # L1 dominates Euclidean displacement throughout every source edge.
    radius_bound = max(sum(abs(x-y) for x,y in zip(p,center)) for p in points)
    n = len(points)
    grid=lcm(*(x.denominator for p in points for x in p))
    integer_points=[tuple(int(x*grid) for x in p) for p in points]
    entries = [(i, _box((p, integer_points[(i+1)%n]))) for i,p in enumerate(integer_points)]
    root = _Node(entries)
    checked = skipped = reductions = axes = 0

    def pair(i, j):
        nonlocal epsilon, checked, skipped, reductions, axes
        if i == j or (i-j) % n in (1,n-1):
            return
        bound2 = 4*(epsilon*radius_bound*grid)**2
        if _gap(entries[i][1],entries[j][1]) > bound2:
            skipped += 1
            return
        if _separating_axis(integer_points[i],integer_points[(i+1)%n],
                            integer_points[j],integer_points[(j+1)%n],bound2):
            axes += 1
            return
        num,den=_integer_distance(integer_points[i],integer_points[(i+1)%n],
                                  integer_points[j],integer_points[(j+1)%n])
        checked += 1
        if num == 0:
            raise ValueError(f'nonadjacent polygon edges intersect: {i}, {j}')
        while 4*(epsilon*radius_bound*grid)**2*den >= num:
            epsilon /= 2
            reductions += 1

    # The closing strand often supplies the sharpest constraint; processing
    # it first permits the spatial tree to prune at the final smaller width.
    for i in range(n-2):
        pair(i, n-1)

    def visit(a, b):
        nonlocal skipped
        if a is not b and _gap(a.box,b.box) > 4*(epsilon*radius_bound*grid)**2:
            skipped += a.size*b.size
            return
        if a.entries is not None and b.entries is not None:
            for i,_ in a.entries:
                for j,_ in b.entries:
                    if (a is not b or i < j) and i != n-1 and j != n-1:
                        pair(i,j)
        elif a is b:
            visit(a.left,a.left)
            visit(a.left,a.right)
            visit(a.right,a.right)
        elif b.entries is not None or (a.entries is None and a.size >= b.size):
            visit(a.left,b)
            visit(a.right,b)
        else:
            visit(a,b.left)
            visit(a,b.right)
    visit(root,root)
    moved = [tuple((1-epsilon)*x+epsilon*c for x,c in zip(p,center)) for p in points]
    return moved, {
        'schema':'jonesrec.radial-collar.v1',
        'source_sha256':_digest(points), 'boundary_sha256':_digest(moved),
        'center':list(map(str,center)), 'epsilon':str(epsilon),
        'maximum_L1_displacement':str(epsilon*radius_bound),
        'vertices':n, 'local_corner_checks':n, 'coplanar_opposite_side_corners':coplanar,
        'exact_nonadjacent_distance_checks':checked, 'box_separated_pairs':skipped,
        'separating_axis_certificates':axes,
        'dyadic_width_reductions':reductions,
        'coordinate_grid_denominator':str(grid),
        'whole_radial_annulus_embedded':True,
        'independent_radial_depths_checked':True,
        'formal_Lean_certificate':False,
        'framing_convention_identified':False,
    }


def isolated_closing_prism(points, moved):
    """Certify a meridional replacement patch for Lê's left closing edge.

    The interior-height closed square prism contains no other radial face.
    Thus a monotone-height diamond helix in it cannot meet another face.
    Only the closing face itself is excluded from this test.
    """
    if points[-1] != (1,1,0) or points[0] != (1,1,1):
        raise ValueError('expected the oriented left vertical closing edge')
    bottom, top = moved[-1],moved[0]
    radius = bottom[0]-1
    if not (radius > 0 and top[0]-1 == radius and bottom[1] == top[1] == 1
            and bottom[2] < top[2]):
        raise ValueError('radial collar does not match the meridional patch')
    for i in range(len(points)-1):
        box = _box((points[i],points[i+1],moved[i],moved[i+1]))
        (lx,hx),(ly,hy),(lz,hz) = box
        if (lz >= top[2] or hz <= bottom[2] or hx < 1-radius or lx > 1+radius
                or hy < 1-radius or ly > 1+radius):
            continue
        raise ValueError(f'meridional patch is not isolated from radial face {i}')
    return {'square_radius':str(radius), 'bottom':str(bottom[2]), 'top':str(top[2]),
            'other_radial_faces_excluded':len(points)-1,
            'isolated_open_height_prism':True}
