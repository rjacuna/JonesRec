"""Fresh-process 5_2 then 6_1 validation against saved independent answers."""
import sys,time,json,gzip,subprocess,os,threading
import psutil,signal
from pathlib import Path
from fractions import Fraction
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path[:0]=[str(HERE),str(ROOT/'twobridge')]
from punctured_fusion import compile_morse
from le_geometry import peripheral,as_curve
from u_support import writhe
from checkpoints import atomic,canonical
from sage.all import matrix
from quantum_longitude import K

def prepare(knot,out,planned=False):
    start=time.monotonic();p,b,rank={'5_2':(7,5,4),'6_1':(9,7,5),'6_2':(11,7,6)}[knot]
    designs={}
    for slope,side in ((0,'U'),(-1,'V')) if knot=='6_2' else enumerate(('U','V')):
        curve=peripheral(p,b,slope)[0];d=compile_morse([curve],horizontal_shear=Fraction(10),loop_slice=Fraction(1,2));w=writhe(as_curve(curve))
        if planned:
            from planner import directions
            screened=directions(curve)
            atomic(out/(side+'_projection_search.json'),canonical(screened))
            if screened['selected_shear'] is not None:d=next(row['diagram'] for row in screened['candidates'] if row['shear']==screened['selected_shear'])
        designs[side]={'diagram':d,'framing':w-d['writhes'][0],'surface_writhe':w,'slope':-slope if knot=='6_2' else slope,'maximum_power':8 if knot=='6_2' else rank-1,'mirror_A':knot=='6_2'}
        if knot=='6_2':designs[side]['surface_writhe']=-w
    if knot=='5_2':
        path=ROOT/'research/burden_expanded_52_20261015/final.json.gz';refs=json.loads(gzip.decompress(path.read_bytes()))['records'];field='polynomial'
        matrices={s:json.loads((ROOT/f'research/insertion_generic_52_20261017/current_final/{s}.json').read_text()) for s in ('U','V')}
    elif knot=='6_1':
        path=ROOT/'research/burden_minimum_20261015/6_1/polished.json.gz';refs=json.loads(gzip.decompress(path.read_bytes()))['records'];field='merged_polynomial'
        family=next(f for f in json.loads(gzip.decompress((ROOT/'research/cloud_benchmark_20261016/frozen_inputs.json.gz').read_bytes()))['families'] if f['knot']==knot);matrices=family['reference_matrices']
    else:
        records=json.loads(gzip.decompress((ROOT/'research/certification_62_20261015/prepared_inputs.json.gz').read_bytes()))
        refs=[{'diagram':r['label'].split(':')[0],'core_power':int(r['label'].split(':')[1]),'polynomial':r['result']['polynomial']} for r in records]
        field='polynomial';matrices=json.loads((ROOT/'research/certification_62_20261015/matrices.json').read_text())
    slides={s:[next(r[field] for r in refs if r['diagram']==s and r['core_power']==j) for j in range(2*rank-2)] for s in ('left','right')}
    atomic(out/'design.json',canonical({'rank':rank,'designs':designs,'saved_slides':slides}))
    expected={s:[next(r[field] for r in refs if r['diagram']==s and r['core_power']==j) for j in range(rank)] for s in ('U','V')}
    if knot=='6_2':expected=json.loads((ROOT/'research/symbolic_color_fusion_62_20261017/measured/columns.json').read_text())
    return matrices,expected,time.monotonic()-start

def trial(knot,root,name,options,max_seconds=180,launcher='run.py'):
    out=root/knot/name;out.mkdir(parents=True)
    matrices,expected,prep=prepare(knot,out,planned=name=='planned')
    cmd=['sage','-python',str(HERE/launcher),'--design',str(out/'design.json'),'--out',str(out),*options]
    start=time.monotonic()
    tree_rss_peak=0;tree_uss_peak=0
    with (out/'run.log').open('w') as log:
        child=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
        while child.poll() is None:
            if time.monotonic()-start>max_seconds:
                os.killpg(child.pid,signal.SIGTERM)
                try:child.wait(timeout=5)
                except subprocess.TimeoutExpired:os.killpg(child.pid,signal.SIGKILL);child.wait()
                report={'knot':knot,'variant':name,'status':'rejected_timeout','budget_seconds':max_seconds,'exact_matrices_equal':False}
                atomic(out/'rejected.json',canonical(report));print(json.dumps(report),flush=True);return report
            rss=uss=0
            try:processes=[psutil.Process(child.pid),*psutil.Process(child.pid).children(recursive=True)]
            except psutil.Error:processes=[]
            for proc in processes:
                try:
                    rss+=proc.memory_info().rss;uss+=proc.memory_full_info().uss
                except psutil.Error:pass
            tree_rss_peak=max(tree_rss_peak,rss);tree_uss_peak=max(tree_uss_peak,uss);time.sleep(.03)
        if child.returncode:raise subprocess.CalledProcessError(child.returncode,cmd)

    process=time.monotonic()-start;verify=time.monotonic()
    for s in ('U','V'):
        if matrix(K,json.loads((out/'results'/f'{s}_matrix.json').read_text()))!=matrix(K,matrices[s]):raise ValueError((knot,name,s,'matrix'))
        got=json.loads((out/'results'/f'{s}_columns.json').read_text())
        if len(got)!=len(expected[s]):raise ValueError('column count mismatch')
        for actual,target in zip(got,expected[s]):
            if {tuple(r[:4]):r[4] for r in actual}!={tuple(r[:4]):r[4] for r in target}:raise ValueError((knot,name,s,'polynomial'))
    verification=time.monotonic()-verify
    result=json.loads((out/'results/result.json').read_text())
    report={'knot':knot,'variant':name,'preparation_seconds':prep,'fresh_process_seconds':process,'verification_seconds':verification,'total_seconds':prep+process+verification,'kernel_seconds':result['current_attempt_seconds'],'peak_rss_bytes':result['peak_rss_bytes'],'exact_matrices_equal':True,'exact_columns_equal':True,'summed_process_rss_peak_bytes':tree_rss_peak,'summed_unique_memory_peak_bytes':tree_uss_peak or None,'generic_polynomials_verified':sum(len(v) for v in expected.values()),'entry_count':2*len(matrices['U'])**2,'publication_order':result['publication_order']}
    # A second fresh process verifies and reuses committed outputs without any
    # contraction: event logs must contain no progress and results stay identical.
    if name=='serial':
        original=(out/'results/result.json').read_bytes();recovery=time.monotonic()
        child=subprocess.run(cmd,capture_output=True,text=True,check=True)
        if '"event"' in child.stdout or original!=(out/'results/result.json').read_bytes():raise ValueError('completed resume recomputed')
        report['completed_resume_seconds']=time.monotonic()-recovery
    atomic(out/'verified.json',canonical(report));print(json.dumps(report),flush=True)
    return report

if __name__=='__main__':
    root=HERE/('validation_'+str(time.time_ns()));root.mkdir()
    reports=[]
    for knot in sys.argv[1:] or ('5_2','6_1'):
        variants=[('serial',[]),('half_first',['--half-first']),('cleared',['--mode','cleared']),('parallel',['--workers','2','--threshold','128']),('source_parallel',['--workers','2','--threshold','128','--partition','source']),('halves_parallel',['--half-workers','2']),('planned',[])]
        if knot=='6_2':variants += [('parallel4',['--workers','4','--threshold','128']),('source_parallel4',['--workers','4','--threshold','128','--partition','source'])]
        for name,opts in variants:
            reports.append(trial(knot,root,name,opts))
    atomic(root/'summary.json',canonical(reports));print('RESULTS '+str(root),flush=True)
