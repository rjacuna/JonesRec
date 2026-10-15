"""All 52 slides with recoverable packed sharing and isolated worker stores."""
import concurrent.futures
import multiprocessing
import argparse,json,sqlite3,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_shared as P
import structural_burden as B
from skein_store import Store,digest
from run import inputs
from checkpoint_archives import restore_store


def worker(row,sources,directory):
    name=row['diagram'];power=row['core_power'];label=f'{name}_{power:02d}'
    path=Path(directory)/(label+'.sqlite')
    if not path.exists() and Path(str(path)+'.gz').exists():restore_store(path)
    store=Store(path)
    B.replay_moves(row['source_spec'],row['selected_moves'],row['selected_spec'])
    with (Path(directory)/(label+'.log')).open('a',buffering=1) as log:
        def progress(event):log.write(json.dumps(event)+'\n')
        poly,result=P.evaluate(row['selected_spec'],store,sources=sources,progress=progress)
    expected=row.get('known_polynomial')
    if expected is not None and B.U.encode(poly)!=expected:raise ValueError(label+' prior exact output mismatch')
    return row,result,str(store.path)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers',type=int,default=2,
                        help='concurrent slides (default: 2; each large frontier needs several GB)')
    parser.add_argument('--directory',default=str(ROOT/'out/preparation_811_packed'))
    parser.add_argument('--min-power',type=int,default=0)
    parser.add_argument('--max-power',type=int,default=25)
    parser.add_argument('--descending',action='store_true')
    args=parser.parse_args()
    if not 1<=args.workers<=4:raise ValueError('worker count must be between one and four')
    directory=Path(args.directory);directory.mkdir(parents=True,exist_ok=True)
    store=Store(directory/'family.sqlite');sources=P.source_identity();rows=list(inputs())
    # Completed scalar-sharing calculations give independent exact controls.
    old=ROOT/'out/preparation_811_20261015.sqlite'
    if old.exists():
        with sqlite3.connect(old.resolve().as_uri()+'?mode=ro',uri=True) as db:
            refs={}
            for text, in db.execute("SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='result'"):
                result=json.loads(text);refs[result['spec_sha256']]=result['polynomial']
        for row in rows:
            if digest(row['selected_spec']) in refs:row['known_polynomial']=refs[digest(row['selected_spec'])]
    family='8_11-packed-slides-'+digest({'inputs':rows,'sources':sources})
    store.put(family,'family',0,{'inputs':rows,'sources':sources,'required_slides':52})
    print(json.dumps({'family':family,'directory':str(directory),'workers':args.workers}),flush=True)
    completed=set(store.slots(family,'slide'))
    pending=[r for r in rows if args.min_power<=r['core_power']<=args.max_power and f"{r['diagram']}:{r['core_power']}" not in completed]
    if args.descending:pending.reverse()
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers,mp_context=multiprocessing.get_context('spawn')) as pool:
        futures=[pool.submit(worker,row,sources,str(directory)) for row in pending]
        for future in concurrent.futures.as_completed(futures):
            row,result,path=future.result();name=row['diagram'];power=row['core_power'];label=f'{name}:{power}'
            store.put(result['task'],'result',0,result)
            store.put(family,'slide',label,{'task':result['task'],'diagram':name,'core_power':power,
                'marked_move_replay':True,'prior_output_matched':row.get('known_polynomial') is not None,
                'checkpoint_store':path,'result_sha256':digest(result)})
            completed.add(label)
            print(json.dumps({'completed':label,'slides':len(completed),'packed_updates':result['packed_updates'],
                              'template_updates':result['template_updates'],'digit_capacity':result['peak_digit_capacity']}),flush=True)
    completed=set(store.slots(family,'slide'))
    if len(completed)==52:
        store.put(family,'complete',0,{'slides':52,'annihilation_started':False})
        print('COMPLETE 52 SLIDES',flush=True)
    else:print(json.dumps({'batch_complete':True,'family_completed':len(completed),'required':52}),flush=True)

if __name__=='__main__':main()
