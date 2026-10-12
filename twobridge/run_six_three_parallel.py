"""Resume the seven tested 6_3 frontiers with no state limit, then certify."""
import argparse
from pathlib import Path
from annihilation_checks import implementation_manifest,preserve_sources
from parallel_backend import parallel,database
from skein_store import Store,digest
from certification_progress import attempt,stage
from trefoil_pipeline import ROOT
from u_laurent_engine import compile_diagram
from u_optimized_pipeline import curve_for,VERSION
from u_resume import resume_frontier
from le_geometry import as_curve
from k811_longitude_first_jet import basis
from run_u_versioned import run


def main(workers=2,db=None):
    source=Store(ROOT/'out/parallel_63/full-2.sqlite')
    destination=Path(db) if db else ROOT/'out/parallel_63/unbounded.sqlite'
    target=Store(destination);target.merge(source.path)
    manifest=implementation_manifest()
    design={'schema':'six-three-unbounded-parallel-v1','presentation':[13,5],
            'state_limit':None,'implementation':manifest}
    task=digest(design);target.put(task,'input',0,design);preserve_sources(target,task,manifest)
    with attempt(target,True,knot='6_3',purpose='unlimited completion'):
        with source.connect() as connection:
            addresses=[r[0] for r in connection.execute("SELECT task FROM skein_bindings WHERE kind='input' AND slot='0' ORDER BY task")]
        columns={}
        for address in addresses:
            item=source.get(address,'input',0)
            if item.get('modular') is not False or 'compilation' not in item:continue
            spec=source.get(item['compilation'],'diagram',0)
            if spec is not None and source.slots(address,'laurent_frontier'):
                j=len(spec['design']['geometry'])-1
                if j in columns:raise ValueError('ambiguous source core power')
                columns[j]=address
        if set(columns)!=set(range(7)):raise ValueError('missing seven tested column checkpoints')
        for j,address in sorted(columns.items()):
            with stage('reuse_tested_frontier',core_power=j):
                spec,compilation=compile_diagram([as_curve(curve_for(13,5,'U'))]+basis(j),target,r3=200,beam=50)
                new=digest({'schema':VERSION+'-Laurent','compilation':compilation,'modular':False})
                target.put(new,'input',0,{'compilation':compilation,'modular':False})
                layer=resume_frontier(source,address,target,new,spec)
                print('REUSED',j,layer,new,flush=True)
        import snappy
        link=snappy.Link('6_3');identification=list(map(str,link.exterior().identify()))
        if '6_3(0,0)' not in identification:raise ValueError('independent knot identification failed')
        braid=list(map(int,link.braid_word()))
        target.put(task,'independent_geometry',0,{'identification':identification,'braid':braid})
        benchmark=ROOT/'aj/data/U_versions_benchmark_33a9abfb3aa64e0b.json'
        with database(destination),parallel(workers):
            result=run('6_3',[13,5],braid,str(benchmark),stage='trace',backend='laurent',
                       max_states=None,certify=True,verbose=True)
        target.put(task,'result',0,result)
        print('SIX_THREE_COMPLETE',task,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workers',type=int,default=2)
    p.add_argument('--db');main(**vars(p.parse_args()))
