"""Find the insertion cut in Lê's box by rotating a side-view camera.

Geometry is kept fixed. The finite search makes progressively smaller rotations
about z and certifies the resulting projection, regular cut and disk piercings.
Failure is reported explicitly, never replaced by an unchecked cut.
"""
from fractions import Fraction as F
from punctured_fusion import compile_morse


def find_side_insertion_cut(curves, *, attempts=16, include_event_heights=False):
    if not isinstance(attempts, int) or attempts < 1:
        raise ValueError('attempts must be a positive integer')
    failures = []
    for k in range(attempts):
        tangent = F(1, 4 * 2**k)
        try:
            diagram = compile_morse(curves, side_tangent=tangent, loop_slice=F(1,2),
                                    include_event_heights=include_event_heights)
        except ValueError as exc:
            failures.append({'rotation_tangent':str(tangent), 'reason':str(exc)})
            continue
        index = next(i for i,event in enumerate(diagram['instructions']) if event[0]=='block_loop')
        block = diagram['instructions'][index]
        diagram['cut'] = {'height':'1/2', 'index':index,
                          'block_start':block[1], 'block_length':block[2]}
        diagram['left'] = diagram['instructions'][:index]
        diagram['right'] = diagram['instructions'][index+1:]
        diagram['side_view_search'] = {'attempts':k+1, 'rejected':failures}
        return diagram
    raise ValueError('No certified side-view insertion cut found: '+str(failures))
