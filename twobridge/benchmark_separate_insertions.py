"""Test 5_2 algebraic insertions at its existing fast cut, without a joint tree."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'twobridge/symbolic_fusion_runtime'),str(ROOT/'twobridge'),str(ROOT)]
from run import execute
from quantum_longitude import K
from sage.all import matrix


def factor_at_existing_cut(original):
    """Move only a braid on the enclosed pair across gamma by naturality.

    Retain U and its original cut verbatim. Adjacent crossings of this pair
    commute with the enclosing loop. Collecting their integer exponents
    proves that V differs from U by one full twist, without a cut search.
    """
    design=deepcopy(original)
    u,v=[design['designs'][s]['diagram']['instructions'] for s in ('U','V')]
    cut=next(i for i,e in enumerate(u) if e[0]=='block_loop')
    marker=u[cut];p,n=marker[1:]
    crossing=u[cut-1]
    if crossing[0]!='crossing' or not p<crossing[1]<p+n:
        raise ValueError('The pair must lie entirely inside the gamma block.')
    position=crossing[1]
    def normal(word):
        i=next(i for i,e in enumerate(word) if e[0]=='block_loop')
        if word[i]!=marker:raise ValueError('Gamma cuts differ.')
        left,right=word[:i],word[i+1:];a=len(left);b=0;exponent=0
        while a and left[a-1][:2]==['crossing',position]:
            a-=1;exponent+=left[a][2]
        while b<len(right) and right[b][:2]==['crossing',position]:
            exponent+=right[b][2];b+=1
        return left[:a],exponent,right[b:]
    lu,eu,ru=normal(u);lv,ev,rv=normal(v)
    if lu!=lv or ru!=rv or abs(ev-eu)!=2:
        raise ValueError('The original diagrams do not differ by one full twist at this cut.')
    sign=(ev-eu)//2;meridian=[['crossing',position,sign]]*2
    derived=u[:cut]+meridian+[marker]+u[cut+1:]
    assert normal(derived)==normal(v)
    entry=design['designs']['V']
    entry['diagram']=deepcopy(entry['diagram'])
    entry['diagram']['instructions']=derived
    entry['diagram']['source_word_before_factoring']=v
    design['cutouts']={'common_prefix':u[:cut],'common_middle':[],
        'common_right':u[cut+1:],'gamma':marker,'meridian':meridian}
    design['existing_cut_factorization']={'pair_position':position,
        'U_exponent':eu,'V_exponent':ev,'gamma_block':[p,n],
        'reason':'Crossings entirely inside the enclosed block commute with gamma.',
        'U_word_and_cut_unchanged':True,'cut_search_performed':False}
    return design


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=ROOT/'out/separate_insertions_52_20261029/benchmark')
    parser.add_argument('--reference-design',type=Path,required=True,help='Archived whole-halves design.')
    parser.add_argument('--backend',choices=('resident','central'),default='resident')
    parser.add_argument('--trials',type=int,default=1)
    parser.add_argument('--ordinary',action='store_true',help='Control using the archived whole-half words and ordinary evaluator.')
    args=parser.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    source=args.reference_design
    original=json.loads(source.read_text())
    design=original if args.ordinary else factor_at_existing_cut(original)
    path=args.out/'design.json';path.write_text(json.dumps(design,indent=2)+'\n')
    records=[]
    for trial in range(args.trials):
        run=args.out/('trial-'+str(trial+1))
        if run.exists():raise FileExistsError('Use a fresh benchmark output directory.')
        started=time.monotonic()
        values,receipt=execute(path,run,workers=1,backend=args.backend,half_first=True,
            task_cache=False,reuse_prefixes=args.ordinary,reserve=0,interval=60,
            algebraic_insertions=False if args.ordinary else 'separate')
        seconds=time.monotonic()-started
        # Read the independent matrices only after reconstruction.
        reference=ROOT/'out/algebraic_meridian_20261029/5_2_result.json'
        old=json.loads(reference.read_text())
        equality={s:values[s]==matrix(K,old['matrices'][s]) for s in ('U','V')}
        record={'trial':trial+1,'seconds':seconds,'exact_U_V':equality,
            'entries_checked':32,'peak_states':receipt['peak_fusion_states'],
            'execution':receipt['execution'],'receipt':str(run/'results/result.json'),
            'matrices':{s:[[str(c) for c in row] for row in values[s].rows()] for s in ('U','V')}}
        records.append(record)
        result={'knot':'5_2','all_passed':all(all(r['exact_U_V'].values()) for r in records),
            'factorization':design.get('existing_cut_factorization'),
            'ordinary_control':args.ordinary,
            'source':str(source),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'scope':'One worker, fresh checkpoints; cached geometry/slides, no cut search, excludes Sage startup.',
            'reference':str(reference),'reference_sha256':hashlib.sha256(reference.read_bytes()).hexdigest(),
            'historical_whole_half_seconds':3.4501710830954835,
            'historical_shared_tree_seconds':48.69443808309734,'records':records}
        (args.out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
        print('RESULT',json.dumps({k:record[k] for k in ('trial','seconds','exact_U_V','peak_states')}),flush=True)
        if not all(equality.values()):raise AssertionError('Exact U/V mismatch.')


if __name__=='__main__':main()
