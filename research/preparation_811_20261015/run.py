"""Prepare every 8_11 slide in an isolated immutable store; resume by rerunning."""
import argparse
import gzip
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
import structural_burden as B
import prepare_shared as P
from skein_store import Store, digest


def load(path):return json.loads(gzip.decompress(path.read_bytes()))


def inputs():
    old=load(ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz')
    base=load(ROOT/'research/burden_62_811_20261015/8_11_envelope.json.gz')
    small=load(ROOT/'research/burden_expanded_811_20261015/small_results.json.gz')
    for power in range(26):
        for name in ['left','right']:
            prior=next(r for r in old['records'] if (r['diagram'],r['core_power'])==(name,power))
            source=next(r for r in base['records'] if (r['diagram'],r['core_power'])==(name,power))
            spec=dict(prior['selected_spec'],order=list(reversed(prior['selected_spec']['order'])))
            moves=source['certificate']['moves'];expected=None
            if power==0:
                saved=next(r for r in small['records'] if r['diagram']==name)
                spec=saved['selected_spec'];moves=saved['selected_moves'];expected=saved['polynomial']
            yield {'diagram':name,'core_power':power,'source_spec':source['source_spec'],
                   'selected_spec':spec,'selected_moves':moves,'known_polynomial':expected}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--store',default=str(ROOT/'out/preparation_811_20261015.sqlite'))
    parser.add_argument('--checkpoint-interval',type=int,default=20)
    parser.add_argument('--power',type=int)
    args=parser.parse_args()
    store=Store(args.store);sources=P.source_identity();rows=list(inputs())
    family='8_11-slides-'+digest({'inputs':rows,'sources':sources})
    store.put(family,'family',0,{'inputs':rows,'sources':sources,'required_slides':52})
    print(json.dumps({'family':family,'store':str(store.path)}),flush=True)
    for row in rows:
        name=row['diagram'];power=row['core_power']
        if args.power is not None and power!=args.power:continue
        B.replay_moves(row['source_spec'],row['selected_moves'],row['selected_spec'])
        def progress(event):print(json.dumps(dict(event,diagram=name,core_power=power)),flush=True)
        poly,result=P.evaluate(row['selected_spec'],store,kernel="scalar",sources=sources,
                               checkpoint_interval=args.checkpoint_interval,progress=progress)
        if row['known_polynomial'] is not None and B.U.encode(poly)!=row['known_polynomial']:
            raise ValueError('known exact output mismatch')
        store.put(family,'slide',f'{name}:{power}',{'task':result['task'],'diagram':name,
                  'core_power':power,'marked_move_replay':True,'result_sha256':digest(result)})
        print(json.dumps({'completed':f'{name}:{power}','updates':result['total_updates_including_templates'],
                          'slots':result['peak_frontier_monomial_slots']}),flush=True)
    complete=len(store.slots(family,'slide'))==52
    if complete:store.put(family,'complete',0,{'slides':52,'annihilation_started':False})
    print(json.dumps({'family_complete':complete,'slides':len(store.slots(family,'slide'))}),flush=True)

if __name__=='__main__':main()
