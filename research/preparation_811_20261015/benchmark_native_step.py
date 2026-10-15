"""Compare a Cython compilation of the unchanged connectivity transition."""
import sys,inspect,time,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import graph_bracket as G
from skein_store import Store
import pyximport
path=Path(__file__).with_name('native_step.pyx')
text='# cython: language_level=3\nfrom graph_bracket import add, neg\n'+inspect.getsource(G.step_match)
if path.exists():assert path.read_text()==text
else:path.write_text(text)
pyximport.install(language_level=3,build_dir=str(ROOT/'out/native-step-build'))
sys.path.insert(0,str(path.parent))
import native_step as module
s=Store(ROOT/'out/preparation_811_packed/left_25.sqlite')
t='packed-shared-preparation-v1-4a803a00f7ec191426da6c41a4ebc9c5af99a6db7390e45abd56f5b32e1ad7ff'
layer=260;meta=s.get(t,'packed_commit',layer);spec=s.get(t,'input',0)['spec'];keys=[]
for h in meta['chunks']:
    for key,rows in s.get(t,'packed_piece',h):
        keys.append(tuple(map(tuple,key)))
        if len(keys)>=1000:break
    if len(keys)>=1000:break
from u_laurent_engine import edges_of,PAIRS
edges=edges_of(spec);done=set(spec['order'][:layer]);v=spec['order'][layer]
for key in keys:
    for exponent,pair in PAIRS:assert G.step_match(key,v,pair,edges,done)==module.step_match(key,v,pair,edges,done)
rows=[]
for repeat in range(3):
    for name,fn in [('python',G.step_match),('cython',module.step_match)]:
        start=time.monotonic()
        for _ in range(10):
            for key in keys:
                for exponent,pair in PAIRS:fn(key,v,pair,edges,done)
        rows.append({'implementation':name,'seconds':time.monotonic()-start,'calls':len(keys)*20})
print(json.dumps({'exact_comparisons':len(keys)*2,'rows':rows}),flush=True)
