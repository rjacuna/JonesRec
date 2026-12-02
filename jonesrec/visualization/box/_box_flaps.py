"""Mirrored fold-back panels; the production curves themselves are unchanged."""
from fractions import Fraction as F


def flaps(data):
    points=[tuple(map(F,p)) for p in data['curves']['plat']]
    result=[]
    for side,hinge,lo,hi in [('Left',F(0),F(0),F(1)),('Right',F(6),F(5),F(6))]:
        segments=[]
        for a,b in zip(points,points[1:]+points[:1]):
            if a[2]==b[2]==1 and lo<=a[0]<=hi and lo<=b[0]<=hi:
                segments.append([a,b])
        def mirror(p):return (2*hinge-p[0],p[1],p[2])
        panel=[mirror((x,y,F(1))) for x,y in [(lo,0),(hi,0),(hi,2),(lo,2)]]
        result.append({'name':side+' flap','hinge':hinge,'panel':panel,
                       'segments':[[mirror(p) for p in seg] for seg in segments],
                       'original':segments})
    return result
