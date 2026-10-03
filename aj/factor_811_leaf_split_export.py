"""Split an actual packed class leaf into bounded compiled proof modules.

This changes representation only. The final exclusion still imports every
point transition, the actual source guards and the packed inverse proof.
Saved states are declarations, never assumptions or trusted receipts.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


def split(source, order, ci, module_prefix, lean_root, chunk_size=4):
    if chunk_size<1: raise ValueError('positive chunk size required')
    ns='JonesRec.Ore.Sys.K811Q2Order%dClass%d'%(order,ci)
    packed='Packed811Order%dClass%d'%(order,ci)
    inverse_start=source.index('namespace '+packed+'\n')
    checkpoint_start=source.index('namespace '+ns+'\nopen JonesRec.Ore.DCurv\n')
    state_starts=list(re.finditer(r'^def xx([0-9]+) :',source,re.M))
    points=list(re.finditer(r'^def LV([0-9]+) :',source,re.M))
    if not state_starts or not points:
        raise ValueError('expected complete source-bound witness checkpoints')
    count=len(points)
    if [int(m[1]) for m in points]!=list(range(count)) or [int(m[1]) for m in state_starts]!=list(range(count+1)):
        raise ValueError('missing or unordered saved states or transitions')
    suffix_start=source.index('theorem suffix%d :'%count)
    if source.count('class_excluded_%d :'%ci)!=1:
        raise ValueError('expected one actual exclusion endpoint')
    modules=[]
    def emit(name,text,audits):
        module=module_prefix+'.'+name
        path=lean_root.joinpath(*module.split('.')).with_suffix('.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        if path.exists(): raise FileExistsError('preserve existing module: '+str(path))
        path.write_text(text)
        modules.append(dict(module=module,path=str(path.resolve()),
          sha256=hashlib.sha256(text.encode()).hexdigest(),audited_theorems=audits))
        return module
    options='set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\n'
    sys=emit('System',source[:inverse_start]+options,
      [ns+'.side_check_%d'%ci])
    inverse=emit('Inverse','import '+sys+'\n'+options+source[inverse_start:checkpoint_start],
      [packed+'.nonsingular'])
    data_text=source[checkpoint_start:state_starts[0].start()]
    if 'theorem cached_rv :' not in data_text:
        raise ValueError('split leaves require the checked reduced-source cache')
    previous=emit('Data','import '+sys+'\n'+options+data_text+'end '+ns+'\n#print axioms '+ns+'.cached_rv\n',
      [ns+'.cached_rv'])
    for first in range(0,count,chunk_size):
        last=min(first+chunk_size-1,count-1)
        text='import '+previous+'\n'+options+'namespace '+ns+'\nopen JonesRec.Ore.DCurv JonesRec.Ore.Native JonesRec.Ore.Sys\n'
        # The preceding module supplies the initial state of this chunk.
        for j in range(first if first==0 else first+1,last+2):
            stop=state_starts[j+1].start() if j<count else points[0].start()
            text+=source[state_starts[j].start():stop]
        stop=points[last+1].start() if last+1<count else suffix_start
        text+=source[points[first].start():stop]+'end '+ns+'\n'
        previous=emit('Points%03d_%03d'%(first,last),text,
          [ns+'.vpos%d'%last,ns+'.apos%d'%last])
    final=emit('Actual','import '+previous+'\nimport '+inverse+'\n'+options+'namespace '+ns+'\nopen JonesRec.Ore.DCurv JonesRec.Ore.Native JonesRec.Ore.Sys\n'+source[suffix_start:],
      [ns+'.class_excluded_%d'%ci])
    return dict(format='split-packed-class/1',target_order=order,class_index=ci,
      source_sha256=hashlib.sha256(source.encode()).hexdigest(),chunk_size=chunk_size,
      point_count=count,modules=modules,final_module=final,kernel_checked=False,
      actual_theorem=ns+'.class_excluded_%d'%ci)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--order',type=int,required=True)
    p.add_argument('--class-index',type=int,required=True)
    p.add_argument('--module-prefix',required=True)
    p.add_argument('--lean-root',type=Path,default=Path(__file__).resolve().parents[1]/'lean')
    p.add_argument('--chunk-size',type=int,default=4)
    p.add_argument('--manifest',type=Path,required=True)
    a=p.parse_args()
    result=split(a.source.read_text(),a.order,a.class_index,a.module_prefix,a.lean_root,a.chunk_size)
    a.manifest.write_text(json.dumps(result,indent=2)+'\n')
    print(result['final_module'])
