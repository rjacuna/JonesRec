"""Bounded 6_3 event pilot. Never builds U/V or starts AWS."""
import os,sys,time,json,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE))
import generic as G
from checkpoints import Store,Results,atomic,canonical,encode_fraction
from kernels import EventPool
from resources import peak_bytes
PIN={'pilot':'6_3-U-left-prefix36-suffix5','schema':1}

def work(mode,out):
    start=time.monotonic();events=json.loads((ROOT/'research/symbolic_color_fusion_63_20261017/design.json').read_text())['designs']['U']['diagram']['instructions']
    if mode=='prepare':
        colors=(G.aa,G.aa);states={(G.bb+G.bb,):G.F(1)}
        for e in events[:36]:colors,states=G.serial_step(colors,states,e)
        s=Store(out/'input',PIN);s.save('prefix',{'colors':[list(c) for c in colors],'states':states,'index':36,'complete':True});s.close()
        print(json.dumps({'prepare_seconds':time.monotonic()-start,'states':len(states)}),flush=True);return
    s=Store(out/'input',PIN);obj=s.load('prefix');s.close();colors=tuple(G.L(*c) for c in obj['colors']);states=obj['states'];restore=time.monotonic()-start
    workers=int(mode);p=EventPool(workers,threshold=1,cache=Results(out/('tasks-'+mode),'pilot-v1'));t=time.monotonic()
    try:
        for e in events[36:41]:colors,states=p.step(colors,states,e)
    finally:p.close()
    elapsed=time.monotonic()-t
    result=Store(out/('output-'+mode),PIN);result.save('result',{'colors':[list(c) for c in colors],'states':states,'complete':True});result.close()
    receipt={'workers':workers,'restore_seconds':restore,'work_including_worker_start_stop_seconds':elapsed,'total_seconds_including_output':time.monotonic()-start,'states':len(states),'peak_parent_rss_bytes':peak_bytes(),'events':p.events}
    atomic(out/('result-'+mode+'.json'),canonical(receipt));print(json.dumps(receipt),flush=True)

if __name__=='__main__':
    if len(sys.argv)>1:work(sys.argv[1],Path(sys.argv[2]))
    else:
        out=HERE/('large_'+str(time.time_ns()));out.mkdir()
        for mode in ('prepare','1','2','4'):
            subprocess.run(['sage','-python',str(__file__),mode,str(out)],check=True)
        a=Store(out/'output-1',PIN);ref=a.load('result');a.close()
        for mode in ('2','4'):
            s=Store(out/('output-'+mode),PIN);got=s.load('result');s.close()
            if ref!=got:raise ValueError('large pilot exact mismatch '+mode)
        atomic(out/'verified.json',canonical({'exact_equal':True,'events':[37,38,39,40,41],'full_63_run_started':False}))
        print('RESULTS '+str(out),flush=True)
