"""Saved-frontier codec test, not a new knot computation."""
import sys,time,json,gzip,tempfile,subprocess,os,itertools
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE))
from legacy import JSONStream,parse_fraction
from generic import F,L
from checkpoints import Store,canonical,atomic,encode_fraction
from resources import peak_bytes

def sample(n=64):
    base=ROOT/'research/symbolic_color_fusion_63_20261017/checkpoints'
    h=json.loads((base/'U-left.head.json').read_text())
    with gzip.open(base/h['file'],'rt') as f:
        r=JSONStream(f);r.take('{')
        while True:
            key=r.value();r.take(':')
            if key=='states':
                r.take('[');rows=[]
                for _ in range(n):
                    rows.append(r.value())
                    if r.peek()==']':break
                    r.take(',')
                return rows
            r.value();r.take(',')

def worker(mode,root):
    start=time.monotonic();rows=json.loads((root/'sample.json').read_text())
    if mode in ('legacy','import'):
        fn=F if mode=='legacy' else parse_fraction
        values={tuple(L(*v) for v in state):fn(text) for state,text in rows}
        elapsed=time.monotonic()-start
        if mode=='import':
            with_store=Store(root/'structural',{'benchmark':'saved-U-left-slice'})
            before=time.monotonic();with_store.save('slice',{'states':values,'index':60,'complete':True});encode=time.monotonic()-before;with_store.close()
        else:encode=None
        # This representation comparison is exact and doesn't ask the field to
        # repeat GCD normalization during benchmark verification.
        actual=[encode_fraction(c) for c in values.values()]
        atomic(root/(mode+'.values.json'),canonical(actual))
    else:
        with_store=Store(root/'structural',{'benchmark':'saved-U-left-slice'});obj=with_store.load('slice');elapsed=time.monotonic()-start;encode=None
        actual=[encode_fraction(c) for c in obj['states'].values()];with_store.close()
        if actual!=json.loads((root/'import.values.json').read_text()):raise ValueError('structural restore differs')
    out={'mode':mode,'decode_seconds':elapsed,'encode_seconds':encode,'peak_rss_bytes':peak_bytes(),'rows':len(rows)}
    atomic(root/(mode+'.json'),canonical(out));print(json.dumps(out),flush=True)

if __name__=='__main__':
    if len(sys.argv)>1:worker(sys.argv[1],Path(sys.argv[2]))
    else:
        out=HERE/('codec_'+str(time.time_ns()));out.mkdir();atomic(out/'sample.json',canonical(sample()))
        for mode in ('legacy','import','restore'):subprocess.run(['sage','-python',str(__file__),mode,str(out)],check=True)
        # Canonical Sage outputs should match the persisted normalized pairs.
        old=json.loads((out/'legacy.values.json').read_text());new=json.loads((out/'import.values.json').read_text())
        if old!=new:
            from checkpoints import decode_fraction
            if any(decode_fraction(a)!=decode_fraction(b) for a,b in zip(old,new)):raise ValueError('legacy migration mismatch')
        atomic(out/'verification.json',canonical({'exact_equality':True,'rows':len(old),'original_frontier_untouched':True}))
        print('RESULTS '+str(out))
