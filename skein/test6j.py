from recoupling import *
# orthogonality of the F-move sandwich: sum_e recouple(x,n,c,n,y,e) * recouple(x,y,e,n,n,c2) == delta(c,c2)
for n in (1, 2):
    for x in range(0, 2 * n + 1, 2):
        for y in range(0, 3 * n + 1):
            cs = [c for c in range(abs(x - n), x + n + 1, 2) if admissible(c, n, y)]
            if not cs: continue
            bad = []
            for c in cs:
                for c2 in cs:
                    s = sum(recouple(x, n, c, n, y, e) * recouple(x, y, e, n, n, c2) for e in range(0, 2 * n + 1, 2) if admissible(x, e, y))
                    if s != (1 if c == c2 else 0): bad.append((c, c2, s))
            print("n=%d x=%d y=%d cs=%s  orthogonality %s" % (n, x, y, cs, "OK" if not bad else "FAILS %s" % bad[:2]))
print("theta(1,1,0)=", theta(1,1,0), " theta(1,1,2)=", theta(1,1,2), " tet(1,1,0|...)=", tet_kl(1,1,0,1,1,0))
print("recouple(1,1,0,1,1,0)=", recouple(1,1,0,1,1,0), " recouple(1,1,0,1,1,2)=", recouple(1,1,0,1,1,2), " recouple(1,1,2,1,1,0)=", recouple(1,1,2,1,1,0), " recouple(1,1,2,1,1,2)=", recouple(1,1,2,1,1,2))
