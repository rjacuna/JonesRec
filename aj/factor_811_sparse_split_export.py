"""Split an already reconstructed sparse Frobenius certificate into modules.

This is only an untrusted representation change. Every chunk imports the
preceding checked power identity, so the final theorem still depends on every
integer packed identity. Separate Lean processes discard reduction caches
between bounded chunks. The manifest is not a successful kernel receipt.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from factor_811_integral_binding_export import fragment


def split(source, data, module_prefix, lean_root, chunk_size=4):
    if chunk_size < 1:
        raise ValueError('chunk size must be positive')
    bank=data['bank']; degree=data['degree']
    ns='JonesRec.Ore.Check.K811.KernelOrbitSparse'+bank
    starts=list(re.finditer(r'^def rn([1-9][0-9]*) :',source,re.M))
    if [int(m.group(1)) for m in starts] != list(range(1,degree+1)):
        raise ValueError('source does not contain the complete ordered Frobenius chain')
    final=source.index('theorem final_residue :')
    end=source.index('\nend '+ns,final)
    if source.count('namespace '+ns)!=1:
        raise ValueError('modular source namespace is not unique')
    modules=[]
    def emit(name,text):
        module=module_prefix+'.'+name
        path=lean_root.joinpath(*module.split('.')).with_suffix('.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        if path.exists():
            raise FileExistsError('refusing to overwrite a split module: '+str(path))
        path.write_text(text)
        modules.append(dict(module=module,path=str(path.resolve()),
          sha256=hashlib.sha256(text.encode()).hexdigest()))
        return module
    header=source[:starts[0].start()]
    header=header.replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false')
    previous=emit('Data',header+'\nend '+ns+'\n#print axioms '+ns+'.power0\n')
    for first in range(1,degree+1,chunk_size):
        last=min(first+chunk_size-1,degree)
        start=starts[first-1].start()
        stop=starts[last].start() if last<degree else final
        text='import '+previous+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\nnamespace '+ns+'\nopen JonesRec.Ore.Native JonesRec.Ore.Sys\n'
        text+=source[start:stop]
        if last==degree:
            text+=source[final:end]
        text+='\nend '+ns+'\n#print axioms '+ns+'.power'+str(last)+'\n'
        previous=emit('Steps%03d_%03d'%(first,last),text)
    actual='import '+previous+'\nimport JonesRec.Ore.Check.K811N.Orbits\nimport JonesRec.Ore.Sys.IntegralReduction\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option Elab.async false\n'+fragment(data,bank,ns)
    final_module=emit('Actual',actual)
    return dict(format='split-sparse-frobenius/1',bank=bank,degree=degree,
      source_sha256=hashlib.sha256(source.encode()).hexdigest(),chunk_size=chunk_size,
      modules=modules,final_module=final_module,kernel_checked=False,
      actual_theorem=ns+'.irreducible_actualcan')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--data',type=Path,required=True)
    p.add_argument('--module-prefix',required=True)
    p.add_argument('--lean-root',type=Path,default=Path(__file__).resolve().parents[1]/'lean')
    p.add_argument('--chunk-size',type=int,default=4)
    p.add_argument('--manifest',type=Path,required=True)
    a=p.parse_args()
    manifest=split(a.source.read_text(),json.loads(a.data.read_text()),a.module_prefix,a.lean_root,a.chunk_size)
    a.manifest.write_text(json.dumps(manifest,indent=2)+'\n')
    print(manifest['final_module'])
