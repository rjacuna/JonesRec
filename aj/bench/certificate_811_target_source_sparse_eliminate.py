"""Checkpoint sparse symbolic source elimination without forming an inverse.

Only pivot ordering comes from the sampled plan. Every symbolic entry is
retained, including entries that vanish at the selection point. Row-operation
histories permit later vector solves and independent original-row replay.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj/bench')]
from sage.all import GF,load
from certificate_811_integrated_augmented_source_relations import origin,atomic_save
OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--count',type=int,default=16)
    args=ap.parse_args();started=time.perf_counter()
    if args.start<0 or not 1<=args.count<=16 or args.start+args.count>239:
        raise ValueError('invalid bounded elimination range')
    planpath=OUT/'actual_raw9_source_sparse_elimination_plan.json'
    plan=json.loads(planpath.read_text());end=args.start+args.count
    if args.start:
        previous=OUT/('actual_raw9_source_sparse_elimination_step'+str(args.start)+'.sobj')
        state=load(str(previous));inputs=state['report']['inputs']+[origin(previous)]
        if state['report']['end']!=args.start:raise ArithmeticError('wrong predecessor checkpoint')
        for item in state['report']['inputs']:
            if origin(Path(item['path']))!=item:raise ArithmeticError('elimination input changed')
    else:
        source=OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
        data=load(str(source));A=data['minor']
        raw=load(str(OUT/'actual_raw9_source_free_target_projection.sobj'))
        F=raw['raw_target_weights'].base_ring();P=F.ring();fp=GF(1000003);N=P.gen()
        def specialize(f):
            num=f.numerator().change_ring(fp)(fp(4),N)
            den=f.denominator().change_ring(fp)(fp(4),N)
            if not den:raise ArithmeticError('symbolic source specialization pole')
            return F(num)/F(den)
        rows={i:{} for i in range(239)}
        for (i,j),f in A.dict().items():
            if f:
                value=specialize(f)
                if value:rows[int(i)][int(j)]=value
        state=dict(rows=rows,pivots=[],histories={i:[] for i in range(239)})
        inputs=[origin(source),origin(planpath)]
    rows=state['rows'];histories=state['histories'];pivots=state['pivots'];updates=0
    for index in range(args.start,end):
        step=plan['pivots'][index];i,j=step['row'],step['column'];pivot=rows.pop(i)
        value=pivot.pop(j,None)
        if not value:raise ArithmeticError('sampled pivot is symbolically zero')
        den=value.denominator()(16)
        if not den or int(value.numerator()(16)/den)!=step['pivot']:
            raise ArithmeticError('symbolic pivot differs from original sampled elimination')
        pivots.append(dict(row=i,column=j,value=value,tail=pivot,history=histories[i]))
        for k,row in rows.items():
            factor=row.pop(j,0)/value
            if not factor:continue
            histories[k].append((i,factor))
            for column,coefficient in pivot.items():
                result=row.get(column,0)-factor*coefficient;updates+=1
                if result:row[column]=result
                else:row.pop(column,None)
        if (index+1)%4==0:print(json.dumps(dict(stage='symbolic_source_pivots',completed=index+1,
            remaining_nonzero=sum(map(len,rows.values())),seconds=time.perf_counter()-started)),flush=True)
    report=dict(status='partial_symbolic_modular_sparse_source_elimination',start=args.start,end=end,
        total_pivots=239,coefficient_field='GF(1000003)(N)',remaining_nonzero=sum(map(len,rows.values())),
        symbolic_scalar_updates=updates,full_inverse_formed=False,original_row_histories_retained=True,
        symbolic_target_closure_proved=False,inputs=inputs,seconds=time.perf_counter()-started)
    state['report']=report;stem='actual_raw9_source_sparse_elimination_step'+str(end)
    atomic_save(OUT/(stem+'.sobj'),state)
    report['artifact']=origin(OUT/(stem+'.sobj'))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='inputs'}),flush=True)


if __name__=='__main__':main()
