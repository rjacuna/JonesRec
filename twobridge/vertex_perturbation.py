"""Deterministic perturbations of exact geometric vertices.

A vertex has the same displacement regardless of polygon traversal, list
position, or serialization. Hashing only chooses bounded horizontal displacements: it is
not a claim of genericity or injectivity. The projection checker must still
reject nongeneric output, and the separation checker certifies the motion.
"""
from fractions import Fraction as F
from hashlib import sha256


def vertex_offsets(point, offset=0):
    """Three exact rational coefficients in [0, 100), [0, 102), [0, 100)."""
    key = ",".join(str(F(coordinate)) for coordinate in point)
    digest = sha256((str(offset) + ":" + key).encode("ascii")).digest()
    denominator = 1 << 64
    return tuple(F(scale * int.from_bytes(digest[8*i:8*i+8], "big"), denominator)
                 for i, scale in enumerate((100, 102, 100)))


def horizontal_vertex(point, offset=0, perturbation=F(1, 10**11)):
    x, y, z = map(F, point)
    dx, dy, _ = vertex_offsets((x, y, z), offset)
    return x + perturbation*dx, y + perturbation*dy, z


def sweep_vertex(point, height_shear=F(0), horizontal_shear=F(0),
                 height_y_shear=F(0), perturbation=F(1, 10**17)):
    x, y, z = map(F, point)
    dx, _, _ = vertex_offsets((x, y, z))
    moved_x = x + perturbation*dx
    # Keep constant-z components planar. Independent height jitter creates
    # tiny Reidemeister-I curls in the projection of the planar basis loops,
    # changing their blackboard framing before evaluation.
    return (moved_x + horizontal_shear*(y-1), y,
            z + height_shear*x + height_y_shear*(y-1)
            + perturbation*(17*moved_x + 3*y))
