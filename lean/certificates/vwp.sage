load('sixj.sage')
load('helpers.sage')
def Ssum(n, p, g):
    s = R(0)
    for b in range(g, min(n, p) + 1):
        s += qi(2*b + 1) * qf(b + g) / (qf(n + b + 1) * qf(p + b + 1) * qf(n - b) * qf(p - b) * qf(b - g))
    return s
for (n, p, g) in [(5, 4, 1), (5, 4, 2), (5, 4, 3), (6, 6, 2), (7, 5, 1), (7, 5, 3), (6, 3, 1)]:
    print(n, p, g, show(Ssum(n, p, g)))
