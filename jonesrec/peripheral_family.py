"""The shared enhanced peripheral word used by plotting and production."""
from copy import deepcopy
from . import _backend
from ._notebook import NotebookObject


class PeripheralWordDiagram(NotebookObject):
    def __init__(self,family,side,power):
        self.family=family;self.side=side;self.power=power
        self.title=f'{family.name}: '+('longitude' if side=='U' else 'longitude + meridian')+f' with {power} copies of γ (enhanced)'
    @classmethod
    def from_file(cls,path):
        import json
        from pathlib import Path
        data=json.loads(Path(path).read_text())
        return PeripheralFamily(data['family'],data.get('name','peripheral')).diagram(data['side'],data['power'])

    @property
    def instructions(self):return deepcopy(self.family.design['designs'][self.side]['diagram']['instructions'])
    @property
    def enhancement_details(self):return deepcopy(self.family.design['cutouts'])
    def enhance(self,**options):
        if not options:return self
        return enhance({'name':self.family.name,'presentation':self.family.design['presentation']},
                       database=self.family.database,**options).diagram(self.side,self.power)
    def split(self):
        from .morse_diagram import MorseSplit
        entry=deepcopy(self.family.design['designs'][self.side]);entry['side']=self.side
        return MorseSplit(entry,title=self.title,power=self.power)
    def morse(self):return self.split()
    def plot(self,*,figsize=None,**options):
        """Plot with an optional (width, height) in inches."""
        indexed=options.pop('indexed',False)
        split=self.split();fig=split.plot(figsize=figsize,**options)
        if indexed:
            k=0;y=0
            for event in split.instructions:
                if event[0]=='crossing':
                    k+=1;fig.axes[0].text(fig.axes[0].get_xlim()[0],y+.5,f'X{k}',fontsize=7)
                y+=2*self.power+1 if event[0]=='block_loop' else 1
        return fig
    def save(self,path,**options):
        from pathlib import Path
        import matplotlib.pyplot as plt
        indexed=options.pop('indexed',False);figsize=options.pop('figsize',None)
        colors=options.pop('colors',None)
        linewidth=options.pop('linewidth',1.8);reference_width=options.pop('reference_width',2.0)
        fig=self.plot(indexed=indexed,figsize=figsize,colors=colors,linewidth=linewidth,reference_width=reference_width);path=Path(path)
        path.parent.mkdir(parents=True,exist_ok=True)
        fig.savefig(path,bbox_inches='tight',**options);plt.close(fig);return path
    def _repr_svg_(self):return self.split()._repr_svg_()
    def _rich_repr_(self,display_manager,**kwargs):
        return self.split()._rich_repr_(display_manager,**kwargs)
    def export(self,path):
        import json
        from pathlib import Path
        path=Path(path);path.write_text(json.dumps({'family':self.family.design,'name':self.family.name,'side':self.side,'power':self.power},indent=2)+'\n');return path
    def __repr__(self):return self.title


class PeripheralFamily:
    def __init__(self,design,name,database=None):self._design=deepcopy(design);self.name=name;self.database=database
    @property
    def design(self):return deepcopy(self._design)
    def diagram(self,side,power):
        if side not in ('U','V') or not 0<=power<self.design['rank']:raise ValueError('Invalid peripheral family member.')
        return PeripheralWordDiagram(self,side,power)
    @property
    def pieces(self):return deepcopy(self.design['cutouts'])


def named_binding(knot, *, max_states=3113,max_extra_crossings=2,pickup=True):
    from ._cache import implementation
    return {'schema':'named-peripheral-family-v1','descriptor':knot._descriptor,
            'receipt':str(knot._receipt),'max_states':max_states,
            'max_extra_crossings':max_extra_crossings,'pickup':pickup,
            'sources':implementation('UV')}


def enhance(context,*,database=None,max_states=3113,max_extra_crossings=2,pickup=True,timeout=None,verbose=False):
    from ._cache import ArtifactCache,implementation
    payload={'presentation':context['presentation'],'max_states':max_states,
             'max_extra_crossings':max_extra_crossings,'pickup':pickup}
    cache=ArtifactCache(database or _backend.root()/'out/jonesrec_ops.sqlite')
    binding={'schema':'relative-peripheral-family-v1','payload':payload,'sources':implementation('UV')}
    design=cache.compute('PERIPHERAL_FAMILY_API',binding,
        lambda:_backend.call('enhance_peripheral_family',payload,timeout=timeout,verbose=verbose))
    return PeripheralFamily(design,context.get('name',str(context['presentation'])),database)
