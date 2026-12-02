"""Exact sweeps of planar connectivity drawings and aligned Morse pictures.

The marked connectivity record (including winding and framing) is retained.
The drawing is an ordinary planar projection; it does not replace that record.
"""
from collections import Counter
from copy import deepcopy
from difflib import SequenceMatcher
from fractions import Fraction


def _cross(a, b):
    return a[0]*b[1]-a[1]*b[0]


def _intersection(a, b, c, d):
    u=(b[0]-a[0],b[1]-a[1]); v=(d[0]-c[0],d[1]-c[1])
    det=_cross(u,v)
    if not det:
        return None
    w=(c[0]-a[0],c[1]-a[1])
    s,t=_cross(w,v)/det,_cross(w,u)/det
    if 0<s<1 and 0<t<1:
        return (a[0]+s*u[0],a[1]+s*u[1])
    return None


class MorseDiagram:
    """Cup/crossing/cap word obtained by sweeping a diagram's planar layout."""

    def __init__(self, diagram):
        self.title=diagram.title
        self.spec=diagram.spec
        self._sweep_layout(diagram.layout())

    @classmethod
    def from_layout(cls, layout, *, crossing_count, title):
        """Sweep an explicit drawing containing all components, including free loops."""
        word = cls.__new__(cls)
        word.title = title
        word.spec = {'order': list(range(crossing_count))}
        word._sweep_layout(layout)
        return word

    def _sweep_layout(self, layout):
        points=[tuple(Fraction(x) for x in p) for p in layout['points']]
        arrows=[tuple(a) for a in layout['arrows']]
        roles=list(layout['arrow_roles'])
        # The orthogonal graph layout omits crossing-free components.
        # Add disjoint diamond projections for those components.
        right=max((p[0] for p in points),default=0)
        for j,_ in enumerate(self.spec.get('loops',[])):
            x=right+40+40*j; n=len(points)
            points.extend([(x,Fraction(10)),(x+10,Fraction(20)),
                           (x,Fraction(30)),(x-10,Fraction(20))])
            arrows.extend((n+k,n+(k+1)%4) for k in range(4))
            role=self.spec.get('loop_roles',[])
            roles.extend([role[j] if j<len(role) else 'loop']*4)
        crossings={}
        for under,over,virtual,label in layout['crossings']:
            if virtual:
                raise ValueError('Virtual crossings cannot be swept as classical crossings.')
            key=tuple(sorted((under,over)))
            crossings[key]=(under,over,label)
        actual={}
        for i,(a,b) in enumerate(arrows):
            for j in range(i+1,len(arrows)):
                c,d=arrows[j]
                if {a,b}&{c,d}:
                    continue
                p=_intersection(points[a],points[b],points[c],points[d])
                if p is not None:
                    actual[i,j]=p
        if set(actual)!=set(crossings):
            raise ValueError('Planar layout crossings do not match the marked graph.')
        incidents=[[] for _ in points]
        for i,(a,b) in enumerate(arrows):
            incidents[a].append(i); incidents[b].append(i)
        if any(len(a)!=2 for a in incidents):
            raise ValueError('Every regular polygon vertex must have degree two.')
        dots=[{'id':d['id'],'point':tuple(Fraction(x) for x in d['point'])}
              for d in layout.get('punctures',[])]
        sites=[*points,*actual.values(),*(d['point'] for d in dots)]
        if len(set(sites))!=len(sites):
            raise ValueError('The planar layout has coincident event sites.')
        # There are only finitely many forbidden slopes. Test them exactly.
        denominator=2
        while True:
            shear=Fraction(1,denominator)
            heights=[-p[1]+shear*p[0] for p in sites]
            if len(set(heights))==len(heights):
                break
            denominator+=1
        self.shear=shear
        height=lambda p:-p[1]+shear*p[0]
        z=[height(p) for p in points]
        events=[(z[i],'vertex',i) for i in range(len(points))]
        events.extend((height(p),'crossing',key) for key,p in actual.items())
        events.extend((height(d['point']),'puncture',j) for j,d in enumerate(dots))
        events.sort()
        def active(h):
            out=[]
            for i,(a,b) in enumerate(arrows):
                if min(z[a],z[b])<h<max(z[a],z[b]):
                    x=points[a][0]+(h-z[a])*(points[b][0]-points[a][0])/(z[b]-z[a])
                    out.append((x,i))
            return [i for x,i in sorted(out)]
        self.events=[]
        self.event_heights=[]
        for k,(h,kind,key) in enumerate(events):
            before=active((events[k-1][0]+h)/2 if k else h-1)
            after=active((events[k+1][0]+h)/2 if k+1<len(events) else h+1)
            item={'before':[roles[i] for i in before],
                  'after':[roles[i] for i in after]}
            if kind=='puncture':
                if before!=after:
                    raise ValueError('A puncture marker must not change the boundary.')
                x=dots[key]['point'][0]
                at=active(h)
                def edge_x(i):
                    a,b=arrows[i]
                    return points[a][0]+(h-z[a])*(points[b][0]-points[a][0])/(z[b]-z[a])
                p=sum(edge_x(i)<x for i in at)
                item.update(kind='puncture',position=p,puncture=dots[key]['id'])
            elif kind=='crossing':
                under,over,label=crossings[key]
                pos=sorted((before.index(under),before.index(over)))
                if pos[1]!=pos[0]+1:
                    raise ValueError('A crossing must exchange adjacent strands.')
                p=pos[0]
                expected=before[:];expected[p:p+2]=expected[p:p+2][::-1]
                if after!=expected:
                    raise ValueError('Crossing does not implement the active-list swap.')
                item.update(kind='crossing',position=p,
                            sign=1 if before[p]==over else -1,crossing=label)
            else:
                edges=incidents[key]
                below=[i for i in edges if i in before]
                above=[i for i in edges if i in after]
                if len(above)==2:
                    p=min(after.index(i) for i in above)
                    if after[p:p+2]!=[i for i in after if i in above] or after[:p]+after[p+2:]!=before:
                        raise ValueError('Cup does not insert an adjacent pair.')
                    if roles[above[0]]!=roles[above[1]]:
                        raise ValueError('Cup joins different components.')
                    item.update(kind='cup',position=p,role=roles[above[0]])
                elif len(below)==2:
                    p=min(before.index(i) for i in below)
                    if before[:p]+before[p+2:]!=after or set(before[p:p+2])!=set(below):
                        raise ValueError('Cap does not remove an adjacent pair.')
                    if roles[below[0]]!=roles[below[1]]:
                        raise ValueError('Cap joins different components.')
                    item.update(kind='cap',position=p,role=roles[below[0]])
                else:
                    if len(below)!=1 or len(above)!=1:
                        raise ValueError('Invalid ordinary vertex.')
                    expected=[above[0] if i==below[0] else i for i in before]
                    if expected!=after or item['before']!=item['after']:
                        raise ValueError('Ordinary vertex changes strand order or component.')
                    continue
            self.events.append(item)
            self.event_heights.append(h)
        if self.events and (self.events[0]['before'] or self.events[-1]['after']):
            raise ValueError('The Morse word does not close.')
        if sum(e['kind']=='crossing' for e in self.events)!=len(self.spec['order']):
            raise ValueError('The sweep lost a marked crossing.')
        self.counts=dict(Counter(e['kind'] for e in self.events if e['kind']!='puncture'))

    @property
    def instructions(self):
        """Zero-based positions; crossing sign specifies the overpassing input."""
        return [(e['kind'],e['position'],e.get('sign',e.get('role')))
                for e in self.events if e['kind']!='puncture']

    def compare(self, enhanced):
        return MorseComparison(self,enhanced)

    def export(self):
        return {'title':self.title,'shear':str(self.shear),'instructions':self.instructions,
                'events':deepcopy(self.events),'marked_spec':deepcopy(self.spec)}


class MorseComparison:
    """Align identical instruction runs; gaps are identity strips."""

    def __init__(self, original, enhanced):
        self.original,self.enhanced=original,enhanced
        def token(e):
            return (e['kind'],e['position'],e.get('sign'),e.get('puncture'),
                    tuple(e['before']),tuple(e['after']))
        matcher=SequenceMatcher(a=[token(e) for e in original.events],
                                b=[token(e) for e in enhanced.events],autojunk=False)
        self.rows=[]
        for tag,a,b,c,d in matcher.get_opcodes():
            for j in range(max(b-a,d-c)):
                self.rows.append((a+j if a+j<b else None,
                                  c+j if c+j<d else None,tag=='equal'))
        self.matched=sum(equal and original.events[a]['kind']!='puncture'
                         for a,_,equal in self.rows if a is not None)

    def plot(self, *, figsize=None, colors=None):
        import matplotlib.pyplot as plt
        from matplotlib.lines import Line2D
        from jonesrec.visualization._colors import resolve_colors
        COLORS=resolve_colors(colors)
        n=max(1,len(self.rows))
        if figsize is None:
            figsize=(16,max(8,n*.25+2))
        fig,axes=plt.subplots(1,2,figsize=figsize,sharey=True)
        max_width=max((len(e[x]) for word in (self.original,self.enhanced)
                       for e in word.events for x in ('before','after')),default=2)
        def color(role):
            return COLORS.get((role or 'plat').split(':')[0],COLORS['plat'])
        def slots(roles):
            return [i-(len(roles)-1)/2 for i in range(len(roles))]
        for side,(ax,word) in enumerate(zip(axes,(self.original,self.enhanced))):
            boundary=[]
            number=0
            for row,pair in enumerate(self.rows):
                index=pair[side];equal=pair[2]
                if index is not None and not equal and word.events[index]['kind']!='puncture':
                    ax.axhspan(row,row+1,color='#fff0d6' if side==0 else '#dbf2ec',zorder=0)
                event=word.events[index] if index is not None else None
                before=boundary;after=boundary if event is None else event['after']
                if event is not None and before!=event['before']:
                    raise ValueError('Alignment changes the Morse boundary.')
                xs,xt=slots(before),slots(after)
                def line(a,b,role):
                    ax.plot([a[0],b[0]],[a[1],b[1]],color=color(role),
                            lw=1.5,solid_capstyle='round',zorder=3)
                kind=event['kind'] if event else 'identity'
                p=event['position'] if event else -1
                if kind=='crossing':
                    for i,role in enumerate(before):
                        j=2*p+1-i if i in (p,p+1) else i
                        a,b=(xs[i],row),(xt[j],row+1)
                        if i in (p,p+1) and i!=(p if event['sign']==1 else p+1):
                            for lo,hi in ((0,.36),(.64,1)):
                                line((a[0]+lo*(b[0]-a[0]),row+lo),
                                     (a[0]+hi*(b[0]-a[0]),row+hi),role)
                        else:line(a,b,role)
                else:
                    for i,role in enumerate(before):
                        if kind=='cap' and i in (p,p+1):continue
                        j=i+(2 if kind=='cup' and i>=p else
                             -2 if kind=='cap' and i>=p+2 else 0)
                        line((xs[i],row),(xt[j],row+1),role)
                    if kind in ('cup','cap'):
                        ends=xt if kind=='cup' else xs
                        y=row+1 if kind=='cup' else row
                        tip=row+.2 if kind=='cup' else row+.8
                        mid=(ends[p]+ends[p+1])/2
                        line((ends[p],y),(mid,tip),event['role'])
                        line((mid,tip),(ends[p+1],y),event['role'])
                        if kind=='cup' and (event['role'] or '').startswith('basis:'):
                            label=int(event['role'].split(':')[1])+1
                            ax.text(mid,tip-.08,rf'$\gamma_{{{label}}}$',
                                    ha='center',va='top',fontsize=8,color=color(event['role']))
                if kind=='puncture':
                    x=(xs[p-1]+xs[p])/2 if 0<p<len(xs) else (
                        xs[0]-1 if p==0 and xs else xs[-1]+1 if xs else 0)
                    ax.scatter([x],[row+.5],s=35,c=COLORS['puncture'],zorder=6)
                    ax.annotate(f"P{event['puncture']}",(x,row+.5),
                                xytext=(5,4),textcoords='offset points',
                                fontsize=9,color=COLORS['puncture'])
                if event and kind!='puncture':
                    number+=1
                    label={'cup':'cup','cap':'cap','crossing':'cross'}[kind]+f" {p}"
                    if kind=='crossing':label+=f" {'+' if event['sign']==1 else '−'}"
                    ax.text(max_width/2+1,row+.5,f'{number:02d}  {label}',
                            va='center',fontsize=8,color='#555' if equal else '#222')
                boundary=after
            ax.set_xlim(-max_width/2-1,max_width/2+4)
            ax.set_ylim(-.5,n+.5)
            ax.set_xticks([]);ax.set_yticks([])
            for spine in ax.spines.values():spine.set_visible(False)
            label='Original' if side==0 else 'Enhanced'
            count=word.counts
            ax.set_title(f"{label}: {count.get('crossing',0)} crossings, "
                         f"{count.get('cup',0)} cups, {count.get('cap',0)} caps",fontsize=12)
        fig.suptitle(self.original.title+' — Morse-word comparison',fontsize=14,y=.995)
        fig.legend(handles=[
            Line2D([],[],color=COLORS['U'],label='Longitude'),
            Line2D([],[],color=COLORS['V'],label='Longitude + meridian'),
            Line2D([],[],color=COLORS['basis'],label='γ-copies'),
            Line2D([],[],color=COLORS['puncture'],marker='o',linestyle='',label='Punctures'),
            Line2D([],[],color='#ebad48',lw=7,label='Original-only event run'),
            Line2D([],[],color='#68bda5',lw=7,label='Enhanced-only event run'),
        ],loc='lower center',ncol=3,fontsize=9)
        fig.text(.5,.052,'Sweep upward ↑  ·  gaps mark underpasses  ·  blank rows are identity strips',
                 ha='center',fontsize=9)
        fig.subplots_adjust(top=.94,bottom=.085,wspace=.15)
        return fig
