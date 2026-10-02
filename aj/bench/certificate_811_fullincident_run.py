"""Reproducible sequential actual8_11 incident-chart fixed-target pilot.

One heavy solver subprocess at a time. Existing artifacts keep chart names;
all local/source/boundary claims retain their exact characteristic scope.
"""
import argparse,json,subprocess,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--chart',choices=['regular12','boundary13'],default='regular12');args=ap.parse_args();start=time.perf_counter();steps=[('firstaxis',['--colors','14']),('quotient',['--formal']),('geometry',[]),('second',[]),('second_chart',[]),('second_project',['--unrestricted-upper']),('third',['--unrestricted-upper']),('third_fixed',['--unrestricted-upper','--allow-upperconstant'])];records=[]
    for script,extra in steps:
        command=['sage','-python',str(ROOT/('aj/bench/certificate_811_fullincident_'+script+'.py')),'--chart',args.chart]+extra;log=OUT/('fullincident_'+args.chart+'_sequential_'+script+'.log');before=time.perf_counter()
        print(json.dumps(dict(phase='fullsource_chart_stage_started',chart=args.chart,stage=script,log=str(log),seconds=before-start)),flush=True)
        with log.open('w') as f:result=subprocess.run(command,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT)
        records.append(dict(stage=script,command=command,log=str(log),exitcode=result.returncode,seconds=time.perf_counter()-before))
        manifest=dict(chart=args.chart,steps=records,exact_raw_operator_path='out/qholo/8_11_ahat.json',source_actual_braid=True,one_solver_job_at_a_time=True,ann_all_proved=False,seconds=time.perf_counter()-start)
        (OUT/('fullincident_'+args.chart+'_sequential_manifest.json')).write_text(json.dumps(manifest,indent=2)+'\n')
        print(json.dumps(dict(phase='fullsource_chart_stage_finished',**records[-1],total_seconds=time.perf_counter()-start)),flush=True)
        if result.returncode:raise SystemExit(result.returncode)
if __name__=='__main__':main()
