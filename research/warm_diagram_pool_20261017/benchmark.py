"""Fresh 6_2: all 32 saved diagrams, U-before-V, exact A; compare pool lifetimes."""
import argparse,contextlib,gzip,hashlib,json,os,runpy,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from sage.all import matrix
from skein_store import Store,digest
from enhanced_certification import export,as_y
from quantum_longitude import K,t,SlideReducer
from parallel_backend import parallel,ordered_map,ProcessMap
import prepare_shared as P
import u_laurent_engine as U


def run(directory,warm,workers,longest_first=False):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=False)
    path=ROOT/'research/certification_62_20261015/prepared_inputs.json.gz'
    prepared=json.loads(gzip.decompress(path.read_bytes()));inputs={r['label']:r for r in prepared}
    assert len(inputs)==32
    source_hash=hashlib.sha256(path.read_bytes()).hexdigest();sources=P.source_identity()
    binding={'prepared_sha256':source_hash,'sources':sources,'warm':warm,'workers':workers,'longest_first':longest_first}
    export(directory/'input.json',binding);store=Store(directory/'family.sqlite');task=digest(binding)
    refs={n:json.loads((ROOT/'research/certification_62_20261015'/f'{n}.json').read_text()) for n in ['U','V']}
    cert=json.loads((ROOT/'research/certification_62_20261015/A_certificate.json').read_text());engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
    def work(label):
        row=inputs[label]
        poly,result=P.evaluate(row['input']['spec'],store,sources=sources,checkpoint_interval=10)
        if U.encode(poly)!=row['result']['polynomial']:raise ValueError('polynomial mismatch: '+label)
        return label,str(as_y(poly)),os.getpid(),result['packed_updates'],result['template_updates']
    stages=[];results={};matrices={};started=time.perf_counter();pool=None
    with parallel(workers,['columns','slides','exact-checks']),contextlib.ExitStack() as stack:
        if warm:pool=stack.enter_context(ProcessMap('columns',work,max_workers=workers))
        for phase,labels in [('slides',[f'{n}:{j}' for n in ['left','right'] for j in range(10)]),
                             ('U',[f'U:{j}' for j in range(6)]),('V',[f'V:{j}' for j in range(6)])]:
            if phase=='V' and not (directory/'U.json').exists():raise ValueError('U not durably published')
            dispatch=sorted(labels,key=lambda label:-(inputs[label]['result']['packed_updates']+inputs[label]['result']['template_updates'])) if longest_first else labels
            begin=time.perf_counter();values=ordered_map('slides' if phase=='slides' else 'columns',work,dispatch,key={'task':task,'phase':phase},pool=pool)
            stages.append({'phase':phase,'seconds':time.perf_counter()-begin,'worker_pids':sorted({r[2] for r in values})})
            for label,value,pid,packed,templates in values:results[label]=value
            if phase=='slides':
                from quantum_longitude import Y
                reducer=SlideReducer(6,{6+j:Y(results[f'right:{j}'])-Y(results[f'left:{j}']) for j in range(10)})
            else:
                from quantum_longitude import Y
                M=reducer.columns([Y(results[label]) for label in labels])*(-K(t)**3)**(-refs[phase]['framing'])
                if M!=matrix(K,refs[phase]['matrix']):raise ValueError('matrix mismatch: '+phase)
                record={'matrix':engine['encode_matrix'](M),'framing':refs[phase]['framing']}
                matrices[phase]=record['matrix']
                store.put(task,'matrix',phase,record);export(directory/(phase+'.json'),record)
    evaluated=time.perf_counter()-started
    source=dict(matrices,geometry=cert['design']['geometry'])
    begin=time.perf_counter()
    with parallel(workers,['exact-checks']):
        E,cal=engine['forward'](source,'6_2',dict(cert['design']['calibration']['honest_J2']),source['geometry'])
        checked=engine['check'](E,cert['design']['stored_A'],store,task)
    if engine['encode_matrix'](E)!=cert['forward_action']:raise ValueError('forward action mismatch')
    if P.source_identity()!=sources:raise ValueError('source changed')
    export(directory/'A_check.json',checked)
    report={'warm':warm,'workers':workers,'longest_first':longest_first,'stages':stages,'diagram_and_matrix_seconds':evaluated,
            'algebra_seconds':time.perf_counter()-begin,'total_seconds':time.perf_counter()-started,
            'all_32_polynomials_equal':True,'U_V_equal':True,'residual':checked['residual'],'replay':False}
    export(directory/'result.json',report);print(json.dumps(report),flush=True)
    return report


def main():
    p=argparse.ArgumentParser();p.add_argument('--directory',type=Path,required=True);p.add_argument('--workers',type=int,default=4);p.add_argument('--warm',action='store_true');p.add_argument('--longest-first',action='store_true');a=p.parse_args()
    run(a.directory,a.warm,a.workers,a.longest_first)

if __name__=='__main__':main()
