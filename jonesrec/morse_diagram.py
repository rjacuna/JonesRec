"""Pictures of the exact prefix/block/suffix decomposition used by fusion."""
from copy import deepcopy
from pathlib import Path
import io
from ._notebook import NotebookObject


class MorseSplit(NotebookObject):
    def __init__(self, record, *, title, power=0):
        self.record=deepcopy(record)
        self.title=title
        self.power=int(power)
        self.instructions=deepcopy(record['diagram']['instructions'])
        cuts=[i for i,e in enumerate(self.instructions) if e[0]=='block_loop']
        if len(cuts)!=1:raise ValueError('Expected exactly one production block-loop instruction.')
        self.cut=cuts[0]
        self.block=tuple(self.instructions[self.cut][1:])
        self.left=deepcopy(self.instructions[:self.cut])
        self.right=deepcopy(self.instructions[self.cut+1:][::-1])
        self._rows,self._boundaries=self._layout()

    def __repr__(self):
        return f'{self.title}: {len(self.left)} left events, {len(self.right)} right events; block {self.block}'

    def _layout(self):
        active=['puncture 1','puncture 2'];boundaries=[active[:]];rows=[]
        for event in self.instructions:
            kind=event[0];old=active[:];p=int(event[1])
            if kind=='cup':
                if not 0<=p<=len(active):raise ValueError('Cup index outside the current boundary.')
                active[p:p]=['insertion','insertion']
            elif kind=='cap':
                if not 0<=p<len(active)-1:raise ValueError('Cap index outside the current boundary.')
                if active[p:p+2]!=['insertion','insertion']:
                    raise ValueError('A cap cannot close a fixed puncture strand.')
                del active[p:p+2]
            elif kind=='crossing':
                if event[2] not in (-1,1):raise ValueError('Crossing sign must be +1 or -1.')
                p-=1
                if not 0<=p<len(active)-1:raise ValueError('Crossing index outside the current boundary.')
                active[p:p+2]=active[p:p+2][::-1]
            elif kind=='block_loop':
                if not 0<=p<p+int(event[2])<=len(active):raise ValueError('Block outside the current boundary.')
            else:raise ValueError(f'Unknown Morse operation: {kind}')
            rows.append((old,active[:],event));boundaries.append(active[:])
        if active!=['puncture 1','puncture 2']:raise ValueError('The word does not close relative to the two punctures.')
        return rows,boundaries

    def plot(self, *, figsize=None):
        """Draw one cut, with all closed γ-loops included in the lower half."""
        import matplotlib.pyplot as plt
        from matplotlib.patches import PathPatch
        from matplotlib.path import Path as MPath
        color='#c75b12' if self.record['side']=='U' else '#7440ac'
        levels=len(self.instructions)+2*self.power
        if figsize is None:figsize=(18,max(9,min(28,levels*.19)))
        fig,axes=plt.subplots(1,3,figsize=figsize)
        def slots(n):return [i-(n-1)/2 for i in range(n)]
        def ink(role):return '#223b5b' if role.startswith('puncture') else color
        def segment(ax,a,b,role):ax.plot([a[0],b[0]],[a[1],b[1]],color=ink(role),lw=1.6,solid_capstyle='round')
        def loops(ax,boundary,y):
            xs=slots(len(boundary));start,count=self.block
            height=2*self.power+1
            centers=[y+1+2*j for j in range(self.power)]
            for i,(x,role) in enumerate(zip(xs,boundary)):
                gaps=[(c+.20,c+.44) for c in centers] if start<=i<start+count else []
                cursor=y
                for lo,hi in gaps:
                    segment(ax,(x,cursor),(x,lo),role);cursor=hi
                segment(ax,(x,cursor),(x,y+height),role)
            lo=xs[start]-.45;hi=xs[start+count-1]+.45
            for j,center in enumerate(centers,1):
                back,front=center-.32,center+.32;cursor=lo
                for x in xs[start:start+count]:
                    ax.plot([cursor,x-.12],[back,back],color='#087f83',lw=1.8)
                    cursor=x+.12
                ax.plot([cursor,hi],[back,back],color='#087f83',lw=1.8)
                ax.plot([lo,lo,hi,hi],[back,front,front,back],color='#087f83',lw=1.8)
                ax.text(lo-.2,center,rf'$\gamma_{{{j}}}$',ha='right',va='center',color='#087f83',fontsize=10)
            return height
        def draw(ax,rows):
            y=0
            for before,after,event in rows:
                kind=event[0];p=int(event[1]);xs,xt=slots(len(before)),slots(len(after))
                if kind=='block_loop':
                    y+=loops(ax,before,y)
                    continue
                if kind=='crossing':
                    p-=1
                    for i,role in enumerate(before):
                        if i not in (p,p+1):segment(ax,(xs[i],y),(xt[i],y+1),role)
                    over=p if int(event[2])==1 else p+1
                    for i in (p,p+1):
                        a=(xs[i],y);b=(xt[2*p+1-i],y+1)
                        if i==over:continue
                        for lo,hi in ((0,.37),(.63,1)):
                            segment(ax,(a[0]+lo*(b[0]-a[0]),y+lo),(a[0]+hi*(b[0]-a[0]),y+hi),before[i])
                    segment(ax,(xs[over],y),(xt[2*p+1-over],y+1),before[over])
                elif kind in ('cup','cap'):
                    for i,role in enumerate(before):
                        if kind=='cap' and i in (p,p+1):continue
                        j=i+(2 if kind=='cup' and i>=p else -2 if kind=='cap' and i>=p+2 else 0)
                        segment(ax,(xs[i],y),(xt[j],y+1),role)
                    pair=xt if kind=='cup' else xs
                    end=y+1 if kind=='cup' else y
                    tip=y+.15 if kind=='cup' else y+.85
                    vertices=[(pair[p],end),(pair[p],tip),(pair[p+1],tip),(pair[p+1],end)]
                    ax.add_patch(PathPatch(MPath(vertices,[MPath.MOVETO,MPath.CURVE4,MPath.CURVE4,MPath.CURVE4]),fill=False,color=color,lw=1.6))
                y+=1
            panel_width=max((max(len(a),len(b)) for a,b,e in rows),default=2)
            ax.set_xlim(-panel_width/2-1,panel_width/2+1);ax.set_ylim(-1,max(1,y)+1)
            ax.set_xticks([]);ax.set_yticks([])
            for spine in ax.spines.values():spine.set_visible(False)
            return y
        side=self.record['side']
        groups=[self._rows,self._rows[:self.cut+1],self._rows[self.cut+1:]]
        labels=['Whole Morse diagram',f'{side}-left, including γ-loops',f'{side}-right']
        heights=[]
        for ax,rows,label in zip(axes,groups,labels):
            heights.append(draw(ax,rows));ax.set_title(label,pad=18,fontsize=12)
        boundary=self._boundaries[self.cut]
        cut_height=self.cut+2*self.power+1
        for ax,y,above in ((axes[0],cut_height,True),(axes[1],heights[1],True),(axes[2],0,False)):
            ax.axhline(y,color='#087f83',ls='--',lw=1)
            font=min(8,225/(ax.get_xlim()[1]-ax.get_xlim()[0]))
            for i,x in enumerate(slots(len(boundary))):
                ax.text(x,y+(.12 if above else -.12),f'C{i}',ha='center',
                        va='bottom' if above else 'top',fontsize=font,color='#087f83',
                        bbox=dict(facecolor='white',edgecolor='none',pad=.4))
        axes[1].annotate('sweep upward',xy=(.97,.8),xytext=(.97,.2),xycoords='axes fraction',ha='center',rotation=90,arrowprops=dict(arrowstyle='->'))
        axes[2].annotate('evaluate downward',xy=(.97,.2),xytext=(.97,.8),xycoords='axes fraction',ha='center',rotation=90,arrowprops=dict(arrowstyle='->'))
        fig.suptitle(self.title+' — one cut above the γ-loops',fontsize=16,y=.992)
        fig.text(.5,.015,'Glue matching C-labels on the two halves. All teal γ-loops lie below the cut, on the left half.\n'
                 'Gaps mark underpasses. Panels are vertically rescaled.',ha='center',fontsize=10)
        fig.subplots_adjust(top=.94,bottom=.08,wspace=.24)
        return fig

    def save(self,path,**options):
        import matplotlib.pyplot as plt
        path=Path(path);fig=self.plot();fig.savefig(path,bbox_inches='tight',**options);plt.close(fig)
        return path

    def _repr_svg_(self):
        import matplotlib.pyplot as plt
        output=io.StringIO();fig=self.plot()
        fig.savefig(output,format='svg',bbox_inches='tight');plt.close(fig)
        return output.getvalue()

    def _rich_repr_(self,display_manager,**kwargs):
        if display_manager.types.OutputHtml in display_manager.supported_output():
            return display_manager.types.OutputHtml(self._repr_svg_())
