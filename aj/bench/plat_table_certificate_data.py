"""Untrusted direct-recoupling table proposals for kernel plat replay.

Input is a plat word, width, cup plans and framing writhe, plus a finite
field point and color. No recurrence is used. Every state transition and
boundary readout remains an obligation of the Lean certificate checker.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'skein'))
import numpy as np
import modjones as mj


def propose(presentation, prime, point, color):
    n, L, p = color, presentation['strands'], prime
    word = presentation['word']
    if n < 0 or L < 2 or L % 2 or any(not 0 < abs(l) < L for l in word):
        raise ValueError('invalid color, width or crossing index')
    mp = mj.ModPoints(p, np.array([point], dtype=np.int64))
    scalar = lambda value: int(np.asarray(value).reshape(-1)[0])
    inv = lambda value: 0 if value % p == 0 else pow(value, -1, p)
    theta = lambda a,b,c: scalar(mp.theta(a,b,c))
    delta = lambda a: scalar(mp.Delta(a))
    recouple = lambda a,b,i,c,d,j: scalar(mp.recouple(a,b,i,c,d,j))

    @lru_cache(None)
    def continuations(x, r):
        if r == 0:
            return ((),) if x == 0 else ()
        return tuple((y,)+tail for y in range(x+n+1) if mj.adm(x,n,y)
                     for tail in continuations(y,r-1))

    paths = [(0,)+tail for tail in continuations(0,L)]

    @lru_cache(None)
    def cup(plan, path):
        if not plan:
            return int(path == (0,))
        m = plan[0]
        if m < 0 or m+2 >= len(path):
            raise ValueError('cup plan does not fit remaining strands')
        x,y = path[m:m+2]
        if path[m+2] != x:
            return 0
        weight = theta(x,0,x)*theta(n,n,0)*inv(delta(0)) % p
        amplitude = weight*recouple(x,n,y,n,x,0)*delta(y) % p
        amplitude = amplitude*inv(theta(x,n,y)*theta(y,n,x)) % p
        return amplitude*cup(plan[1:],path[:m+1]+path[m+3:]) % p

    @lru_cache(None)
    def block(x,z,sign,y,yp):
        total = 0
        for e in range(0,2*n+1,2):
            if not mj.adm(x,e,z):
                continue
            we = theta(x,e,z)*theta(n,n,e)*inv(delta(e)) % p
            dy = delta(yp)*inv(theta(x,n,yp)*theta(yp,n,z)) % p
            total += recouple(x,n,y,n,z,e)*scalar(mp.twist(n,n,e,sign))*we*recouple(x,n,yp,n,z,e)*dy
        return total % p

    bot, top = tuple(presentation['bottom_plan']),tuple(presentation['top_plan'])
    state = {path:cup(bot,path) for path in paths}
    states = [[state[path] for path in paths]]
    for letter in word:
        j = abs(letter)
        new = {}
        for path in paths:
            x,z = path[j-1],path[j+1]
            value = 0
            for y in range(min(x,z)+n+1):
                if mj.adm(x,n,y) and mj.adm(y,n,z):
                    prior = path[:j]+(y,)+path[j+1:]
                    value += state.get(prior,0)*block(x,z,1 if letter>0 else -1,y,path[j])
            new[path] = value % p
        state = new
        states.append([state[path] for path in paths])
    metric = []
    for path in paths:
        weight = 1
        for m in range(L):
            weight = weight*theta(path[m],n,path[m+1])*inv(delta(path[m+1])) % p
        metric.append(weight)
    caps = [cup(top,path) for path in paths]
    closure = sum(caps[i]*metric[i]*state[path] for i,path in enumerate(paths)) % p
    wr = presentation['writhe']
    normalized = closure*pow(point,-wr*n*(n+2),p)*inv(scalar(mp.qint(n+1))) % p
    if n*(wr+1) % 2:
        normalized = -normalized % p
    return dict(presentation=presentation, prime=p, A=point, color=n,
        paths=paths, states=states, cap_values=caps, metric_values=metric,
        closure=closure, normalized=normalized,
        kernel_transitions_checked=False, ann_all_proved=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--presentation', type=Path)
    parser.add_argument('--color', type=int, required=True)
    parser.add_argument('--prime', type=int, default=113)
    parser.add_argument('--point', type=int, default=12)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    presentation = json.loads(args.presentation.read_text()) if args.presentation else dict(
        strands=4,word=[2,2,-1,2,2,-1,-1,2],bottom_plan=[0,0],top_plan=[0,0],writhe=4)
    if args.output.exists():
        raise ValueError('preserve existing table proposal')
    result = propose(presentation,args.prime,args.point,args.color)
    with args.output.open('x') as stream:
        json.dump(result,stream,indent=2)
        stream.write('\n')
    print(json.dumps(dict(color=args.color, paths=len(result['paths']),
        transitions=len(presentation['word']), normalized=result['normalized'],
        kernel_checked=False)))


if __name__ == '__main__':
    main()
