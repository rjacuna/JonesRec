"""Bounded fresh rank probes at a common source prime AND starting point.

Matrices/inverses are independently reconstructed. The purpose is to test
whether source/exterior-prefix kernel checks can be shared across classes.
No probe is a class exclusion; original certificates and checked leaves remain
untouched. A future cache must bind source, q, prime, exterior order and x0.
"""
import argparse,copy,hashlib,json,time,importlib.util,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def run(certificate,targets,output,prime=None,point=None):
    if not 1<=len(targets)<=2:raise ValueError('probe is bounded to one or two classes')
    raw=certificate.read_bytes();original=json.loads(raw);seed=original['orders']['2']['classes'][5]['witness'];p,x0=seed['p'],seed['x0']
    if (prime is None)!=(point is None):raise ValueError('prime and point must be specified together')
    if prime is not None:p,x0=prime,point
    sys.path.insert(0,str(ROOT/'lean/gen/packed'))
    spec=importlib.util.spec_from_file_location('_811_packed_extract',ROOT/'lean/gen/packed/from_mincert.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    output.mkdir(parents=True,exist_ok=True);reports=[]
    for order,ci in targets:
        changed=copy.deepcopy(original);rec=changed['orders'][str(order)]
        if rec['operator']!='R':raise ValueError('probe requires actual R source bank')
        w=rec['classes'][ci]['witness'];old=(w['p'],w['x0']);w['p']=p;w['x0']=x0
        stem=output/f'order{order}_class{ci}';cp=stem.with_suffix('.certificate.json');mp=stem.with_suffix('.matrix.json');rp=stem.with_suffix('.producer.json')
        if any(path.exists() for path in [cp,mp,rp]):raise FileExistsError('preserve earlier probe')
        cp.write_text(json.dumps(changed)+'\n');start=time.perf_counter();data=mod.extract(changed,order,ci);mp.write_text(json.dumps(data)+'\n')
        report=dict(format='common-prime-and-point-probe/1',target_order=order,class_index=ci,source_operator='R',specialization=2,prime=p,x0=x0,exterior_order=rec['k'],matrix_dimension=len(data['A']),degree=rec['classes'][ci]['d'],original_prime=old[0],original_x0=old[1],original_certificate_sha256=hashlib.sha256(raw).hexdigest(),certificate_sha256=hashlib.sha256(cp.read_bytes()).hexdigest(),matrix_sha256=hashlib.sha256(mp.read_bytes()).hexdigest(),seconds=time.perf_counter()-start,kernel_checked=False,minimality='not_certified')
        rp.write_text(json.dumps(report,indent=2)+'\n');reports.append(report);print(json.dumps(report),flush=True)
    return reports
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--certificate',type=Path,default=ROOT/'out/mincert/8_11_g2_system.json');p.add_argument('--target',nargs=2,type=int,action='append',required=True);p.add_argument('--prime',type=int);p.add_argument('--point',type=int);p.add_argument('--output-dir',type=Path,required=True);a=p.parse_args();run(a.certificate,a.target,a.output_dir,a.prime,a.point)
