"""Relative colored tangle evaluation by KL fusion, without strand cabling.

The two removed vertical strands become colored probes, fused to a specified
total color. A loop about a probe of color a has value
-(A^(2a+2)+A^(-2a-2)); a loop about both uses the total color.
Crossings use F * diagonal(twist) * F, cups and caps use the zero channel.
This module does not construct a knot-exterior longitude matrix.
"""
from functools import lru_cache
from fractions import Fraction as Q
from skein2disk import Curve, monotone_pieces, x2_at, seg_intersection


def relative_degree_bound(curves):
    """Cancellation-free max-plus bound, without any Laurent coefficients.

    This small topological bound calculation may use parallel uncolored cores;
    evaluation of the actual coefficients uses colored cores instead.
    """
    import graph_bracket as graph
    edges,loops=graph.from_curves(curves)
    edges,factor,_=graph.simplify(edges)
    edges=graph.decode(graph.canonical(edges))
    states={():0}; done=set()
    for vertex in graph.crossing_order(edges):
        new={}
        for key,degree in states.items():
            for pair in ([(0,1),(2,3)],[(0,3),(1,2)]):
                target,closed=graph.step_match(key,vertex,pair,edges,done)
                candidate=degree+sum(abs(u)==abs(v)==1 for u,v in closed)
                new[target]=max(new.get(target,-1),candidate)
        states=new; done.add(vertex)
    return (states[()]+max(m[3] for m in factor.d)
            +sum(abs(u)==abs(v)==1 for u,v in loops))


class KLField:
    """The existing Kauffman--Lins formulas evaluated in a supplied field."""
    def __init__(self, field, value):
        self.field, self.A = field, field(value)
        if not self.A or self.A**4 == 1:
            raise ValueError('singular quantum integer parameter')

    @staticmethod
    def admissible(a, b, c):
        return (a+b+c) % 2 == 0 and abs(a-b) <= c <= a+b

    @lru_cache(None)
    def qi(self, n):
        return (self.A**(2*n)-self.A**(-2*n))/(self.A**2-self.A**-2)

    @lru_cache(None)
    def fact(self, n):
        if n < 0:
            raise ValueError('negative quantum factorial')
        answer = self.field(1)
        for j in range(1, n+1):
            answer *= self.qi(j)
        return answer

    def delta(self, n):
        return (-1)**n*self.qi(n+1)

    @lru_cache(None)
    def theta(self, a, b, c):
        if not self.admissible(a,b,c):
            return self.field(0)
        m,n,p = (a+b-c)//2,(b+c-a)//2,(a+c-b)//2
        return ((-1)**(m+n+p)*self.fact(m+n+p+1)*self.fact(m)*self.fact(n)*self.fact(p)
                /(self.fact(m+n)*self.fact(n+p)*self.fact(m+p)))

    @lru_cache(None)
    def tet(self, a,b,e,c,d,f):
        if not all(self.admissible(*tri) for tri in ((a,d,e),(b,c,e),(a,b,f),(c,d,f))):
            return self.field(0)
        aa = [(a+d+e)//2,(b+c+e)//2,(a+b+f)//2,(c+d+f)//2]
        bb = [(b+d+e+f)//2,(a+c+e+f)//2,(a+b+c+d)//2]
        prefactor = self.field(1)
        for j in bb:
            for i in aa:
                prefactor *= self.fact(j-i)
        for i in (a,b,c,d,e,f):
            prefactor /= self.fact(i)
        answer = self.field(0)
        for k in range(max(aa),min(bb)+1):
            term = (-1)**k*self.fact(k+1)
            for i in aa:
                term /= self.fact(k-i)
            for j in bb:
                term /= self.fact(j-k)
            answer += term
        return prefactor*answer

    @lru_cache(None)
    def F(self,a,b,i,c,d,j):
        if not all(self.admissible(*tri) for tri in ((a,b,i),(c,d,i),(a,d,j),(b,c,j))):
            return self.field(0)
        return self.tet(a,d,i,c,b,j)*self.delta(j)/(self.theta(a,d,j)*self.theta(b,c,j))

    def twist(self,a,b,c,sign):
        answer = (-1)**((a+b-c)//2)*self.A**((c*(c+2)-a*(a+2)-b*(b+2))//2)
        return answer if sign > 0 else 1/answer


class FusionState:
    """Left-associated fusion trees; external colors may differ and change order."""
    def __init__(self, rules, colors, total):
        self.rules, self.colors = rules, list(colors)
        if len(colors) != 2 or not rules.admissible(*colors,total):
            raise ValueError('start with two admissible probe colors')
        self.states = {(colors[0],total):rules.field(1)}
        self.peak = 1

    def install(self, answer):
        self.states = {tree:c for tree,c in answer.items() if c}
        self.peak = max(self.peak,len(self.states))

    def cross(self,k,sign):
        r=self.rules; a,b=self.colors[k:k+2]; out={}
        for tree,value in self.states.items():
            x=tree[k-1] if k else 0
            i,y=tree[k:k+2]
            for new in range(abs(x-b),x+b+1,2):
                if not r.admissible(new,a,y):
                    continue
                coefficient=r.field(0)
                for e in range(abs(a-b),a+b+1,2):
                    coefficient += r.F(x,a,i,b,y,e)*r.twist(a,b,e,sign)*r.F(b,a,e,y,x,new)
                target=tree[:k]+(new,)+tree[k+1:]
                out[target]=out.get(target,r.field(0))+value*coefficient
        self.colors[k:k+2]=[b,a]
        self.install(out)

    def cup(self,k,n):
        r=self.rules; out={}
        for tree,value in self.states.items():
            x=tree[k-1] if k else 0
            for u in range(abs(x-n),x+n+1,2):
                target=tree[:k]+(u,x)+tree[k:]
                out[target]=out.get(target,r.field(0))+value*r.F(n,n,0,x,x,u)
        self.colors[k:k]=[n,n]
        self.install(out)

    def cap(self,k):
        r=self.rules; n=self.colors[k]
        if self.colors[k+1] != n:
            raise ValueError('cap joins different colors')
        out={}
        for tree,value in self.states.items():
            x=tree[k-1] if k else 0
            if tree[k+1] != x:
                continue
            coefficient=r.F(x,n,tree[k],n,x,0)*r.delta(n)
            target=tree[:k]+tree[k+2:]
            out[target]=out.get(target,r.field(0))+value*coefficient
        del self.colors[k:k+2]
        self.install(out)


def compile_tangle(curves):
    """Shear the actual 3D curves; keep two infinite vertical probe strands.

    No crossing resolutions and no colored cables are generated here.
    The input perturbation is the caller's responsibility, as in graph_bracket.
    """
    alpha,beta,gamma=Q(13,37),Q(11,31),Q(1,100003)
    pieces={}; events=[]; segments=[]; projected_curves=[]
    for ci,curve in enumerate(curves):
        verts=[]; heights=[]
        for i,(xx,yy) in enumerate(curve.v):
            layer=curve.layers[i]
            z=layer[0] if isinstance(layer,tuple) else layer
            verts.append((xx+alpha*z+gamma*yy,yy+beta*z))
            heights.append(z)
        projected=Curve(verts,[(heights[i],heights[(i+1)%len(verts)]) for i in range(len(verts))])
        projected_curves.append(projected)
        ps,cups,caps=monotone_pieces(projected,ci)
        for p in ps:
            pieces[p['id']]=p
            for si,layer in p['segs']:
                segments.append((projected.v[si],projected.v[(si+1)%len(verts)],layer,p['id'],ci,si))
        events.extend(('cup',)+tuple(e) for e in cups)
        events.extend(('cap',)+tuple(e) for e in caps)
    def height(a,b,zz,point):
        s=(point[0]-a[0])/(b[0]-a[0])
        return zz[0]+s*(zz[1]-zz[0])
    for index,(a,b,zz,pa,ci,si) in enumerate(segments):
        for c,d,ww,pb,cj,sj in segments[index+1:]:
            if pa == pb or ci == cj and (abs(si-sj)==1 or {si,sj}=={0,len(curves[ci].v)-1}):
                continue
            point=seg_intersection(a,b,c,d)
            if point is None:
                continue
            za,zb=height(a,b,zz,point),height(c,d,ww,point)
            if za == zb:
                raise ValueError('intersecting input strands')
            events.append(('cross',*point,pa,pb,pa if za>zb else pb))
        for probe,xx in enumerate((1,5)):
            fa=a[1]-beta/alpha*(a[0]-xx-gamma)-1
            fb=b[1]-beta/alpha*(b[0]-xx-gamma)-1
            if not fa or not fb:
                raise ValueError('probe crossing at projected vertex; change shear')
            if fa*fb>=0:
                continue
            s=fa/(fa-fb)
            point=tuple(a[j]+s*(b[j]-a[j]) for j in range(2))
            zp=(point[0]-xx-gamma)/alpha
            zc=zz[0]+s*(zz[1]-zz[0])
            if zp == zc:
                raise ValueError('link meets removed vertical strand')
            pid=(-1,probe)
            events.append(('cross',*point,pa,pid,pa if zc>zp else pid))
    events.sort(key=lambda e:e[1])
    if len({e[1] for e in events}) != len(events):
        raise ValueError('coincident event abscissae')
    def writhe(curve):
        answer=0
        ss=curve.segments()
        for i,(a,b,zz,_) in enumerate(ss):
            for j,(c,d,ww,_) in enumerate(ss[i+1:],i+1):
                if j==i+1 or i==0 and j==len(ss)-1:
                    continue
                point=seg_intersection(a,b,c,d)
                if point is None:
                    continue
                def hh(p,q,layer):
                    if not isinstance(layer,tuple):
                        return layer
                    return layer[0]+(point[0]-p[0])/(q[0]-p[0])*(layer[1]-layer[0])
                difference=hh(a,b,zz)-hh(c,d,ww)
                determinant=(b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
                if not difference or not determinant:
                    raise ValueError('singular self crossing')
                answer += 1 if difference*determinant>0 else -1
        return answer
    return {'pieces':pieces,'events':events,'alpha':alpha,'beta':beta,'gamma':gamma,
            'framing_correction':[writhe(c)-writhe(p) for c,p in zip(curves,projected_curves)]}


def evaluate(compiled, colors, probes, total, rules):
    """Evaluate one relative colored diagram on an admissible probe channel."""
    if not rules.admissible(*probes,total):
        raise ValueError('inadmissible probes')
    # Positive beta/alpha places the right probe below the left probe.
    active=[(-1,1),(-1,0)]
    state=FusionState(rules,[probes[1],probes[0]],total)
    pieces,events=compiled['pieces'],compiled['events']
    alpha,beta,gamma=compiled['alpha'],compiled['beta'],compiled['gamma']
    def ordinate(pid,xx):
        if pid[0] == -1:
            return 1+beta/alpha*(xx-(1,5)[pid[1]]-gamma)
        return x2_at(pieces[pid],xx)
    for index,event in enumerate(events):
        kind,xx,yy,pa,pb=event[:5]
        if kind=='cup':
            xe=(xx+events[index+1][1])/2 if index+1<len(events) else xx+1
            lo,hi=sorted((pa,pb),key=lambda p:ordinate(p,xe))
            k=sum(ordinate(p,xx)<yy for p in active)
            state.cup(k,colors[pa[0]])
            active[k:k]=[lo,hi]
        elif kind=='cap':
            k=min(active.index(pa),active.index(pb))
            if set(active[k:k+2]) != {pa,pb}:
                raise ValueError('nonadjacent cap')
            state.cap(k)
            del active[k:k+2]
        else:
            k=min(active.index(pa),active.index(pb))
            if set(active[k:k+2]) != {pa,pb}:
                raise ValueError('nonadjacent crossing')
            # This is the same rising-overstrand sign as the existing sweep.
            sign=1 if event[5] == active[k] else -1
            state.cross(k,sign)
            active[k:k+2]=active[k:k+2][::-1]
    if active != [(-1,1),(-1,0)]:
        raise ValueError('unclosed relative tangle')
    value=state.states.get((probes[1],total),rules.field(0))
    for n,w in zip(colors,compiled['framing_correction']):
        value *= ((-1)**n*rules.A**(n*(n+2)))**w
    return value,{'events':len(events),'peak_states':state.peak}
