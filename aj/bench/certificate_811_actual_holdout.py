"""Independent late-color raw8_11 Ahat holdout from actual finite channel sums.

No reconstructed recurrence generates F. Source is the braid-defined Newton
network, whose equality to the actual braid is separately kernel-proved.
Finite-field holdouts are diagnostics and never an AnnAll certificate.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF
from certificate_811_network import evaluator
from certificate_811_local import OUT

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--colors',nargs='+',type=int,default=[31,37,43]);ap.add_argument('--prime',type=int,default=1000003);ap.add_argument('--A',type=int,default=2);args=ap.parse_args();start=time.perf_counter();F=GF(args.prime);A=F(args.A);v=A**2;q=A**(-4);rawpath=ROOT/'out/qholo/8_11_ahat.json';raw=json.loads(rawpath.read_text());order=max(b for b,j,e,c in raw['coefficients']);source=evaluator(v);wanted=sorted({n+b for n in args.colors for b in range(order+1)});values={}
    for n in wanted:
        values[n]=source(n)
        print(json.dumps(dict(phase='actual_braid_channel_holdout_value',color=n,seconds=time.perf_counter()-start)),flush=True)
    qe={e:q**e for b,j,e,c in raw['coefficients']};indices={j for b,j,e,c in raw['coefficients']};checks=[]
    for n in args.colors:
        Q=q**n;Qj={j:Q**j for j in indices};coefficients=[F(0)]*(order+1)
        for b,j,e,c in raw['coefficients']:coefficients[b]+=F(c)*qe[e]*Qj[j]
        residual=sum((coefficients[b]*values[n+b] for b in range(order+1)),F(0));checks.append(dict(color=n,residual=int(residual),operator_specialization_nonzero=any(coefficients)))
        if residual:raise ArithmeticError('raw stored Ahat fails independently generated actual braid channel source atcolor'+str(n))
    report=dict(source='actual 4-strand braid [2,2,-1,2,2,-1,-1,2] Newton channel finite sums',source_uses_guessed_output_recurrence=False,source_Lean_bridge='JonesRec.Holonomic.ChannelNetwork811.jones_channel_source',knot='8_11',n_convention='F(n)=normalized colored Jones at color n+1',operator_SHA256=hashlib.sha256(rawpath.read_bytes()).hexdigest(),operator_raw_rows=len(raw['coefficients']),operator_content_division_used=False,prime=args.prime,A=args.A,v=int(v),q=int(q),order=order,actual_source_values={str(n):int(x) for n,x in values.items()},holdouts=checks,all_holdouts_passed=True,finite_field_diagnostic_only=True,ann_all_proved=False,seconds=time.perf_counter()-start)
    (OUT/'actual_braid_Ahat_late_holdout.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:x for k,x in report.items() if k!='actual_source_values'}),flush=True)
if __name__=='__main__':main()
