"""Measure only the new annular-action construction; use stored baseline runs."""
import sys,time,json,gzip,resource,hashlib,os
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'twobridge'))
import action
OUT=HERE/'measured'
from skein_store import canonical


def write(name,value):
    OUT.mkdir(exist_ok=True)
    path=OUT/name
    with path.open('x') as f:json.dump(value,f,sort_keys=True);f.flush();os.fsync(f.fileno())

def record(values):return [[list(key),[[*m,c] for m,c in sorted(p.items())]] for key,p in values.items()]
def encode(p):return [[*m,c] for m,c in sorted(p.items())]

def main():
    start=time.perf_counter();stages=[];outputs={};stats={};operators={}
    for slope,side in enumerate(('U','V')):
        begin=time.perf_counter();parts,n,geometry=action.split(slope)
        stages.append({'stage':side+'_geometry','seconds':time.perf_counter()-begin})
        write(side+'_geometry.json',dict(geometry,parts={k:[[v,h,u,j,*w] for (v,h),((u,j),w) in e.items()] for k,e in parts.items()}))
        pieces={};piece_stats={};begin=time.perf_counter()
        for name,edges in parts.items():
            if name=='annulus' and action.kernel_identity(edges) in operators:
                pieces[name]=operators[action.kernel_identity(edges)].kernel
                piece_stats[name]={'reused_identical_geometric_annulus':True}
            else:pieces[name],piece_stats[name]=action.evaluate_piece(edges)
            write(side+'_'+name+'.json',{'values':record(pieces[name]),'stats':piece_stats[name]})
        stages.append({'stage':side+'_fixed_tangle_contractions','seconds':time.perf_counter()-begin})
        identity=action.kernel_identity(parts['annulus'])
        if identity not in operators:operators[identity]=action.InsertionAction(pieces['annulus'],n)
        insertion=operators[identity];values=pieces['inner']
        for j in range(4):
            begin=time.perf_counter();outputs[side,j]=action.close(values,pieces['outer'],n)
            stages.append({'stage':f'{side}_{j}_closure','seconds':time.perf_counter()-begin})
            write(f'{side}{j}_polynomial.json',encode(outputs[side,j]))
            print(side,j,'closed',len(values),'states',len(outputs[side,j]),'terms',time.perf_counter()-start,flush=True)
            if j<3:
                begin=time.perf_counter();values=insertion.apply(values)
                stages.append({'stage':f'{side}_{j+1}_insertion','seconds':time.perf_counter()-begin})
                write(f'{side}{j+1}_frontier.json',record(values))
                print(side,j+1,'inserted',len(values),'states',len(insertion.images),'action columns',time.perf_counter()-start,flush=True)
        stats[side]={'geometry':geometry,'pieces':piece_stats,'compiled_action_columns':len(insertion.images),'annular_compositions':insertion.transitions}
        write(side+'_action.json',[{'input':list(key),'image':record(value)} for key,value in insertion.images.items()])
    # References are opened only after every new target polynomial is produced.
    begin=time.perf_counter()
    raw=(ROOT/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()
    refs=json.loads(gzip.decompress(raw))['records']
    for (side,j),p in outputs.items():
        expected={tuple(r[:4]):r[4] for r in next(r for r in refs if r['diagram']==side and r['core_power']==j)['polynomial']}
        if p!=expected:
            write('mismatch.json',{'side':side,'j':j,'actual':encode(p),'expected':encode(expected)})
            raise AssertionError(('polynomial mismatch',side,j))
    stages.append({'stage':'all_eight_polynomial_verifications','seconds':time.perf_counter()-begin})
    begin=time.perf_counter()
    from quantum_longitude import K,t,x,Y,SlideReducer
    from sage.all import matrix
    from k811_longitude_first_jet import product_jet
    def to_y(p):return Y(sum(c*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
    slides={(r['diagram'],r['core_power']):to_y({tuple(v[:4]):v[4] for v in r['polynomial']}) for r in refs if r['diagram'] in ('left','right')}
    reducer=SlideReducer(4,{4+j:slides['right',j]-slides['left',j] for j in range(6)})
    for slope,side in enumerate(('U','V')):
        writhe=product_jet(action.peripheral(7,5,slope)[0],0)[1](x=-2,y=-2)/6
        assert writhe.denominator()==1
        actual=reducer.columns([to_y(outputs[side,j]) for j in range(4)])*(-K(t)**3)**(-int(writhe)-slope)
        expected=json.loads((ROOT/f'research/insertion_generic_52_20261017/current_final/{side}.json').read_text())
        assert actual==matrix(K,[[K(c) for c in row] for row in expected])
        write(side+'_matrix.json',[[str(c) for c in row] for row in actual.rows()])
    stages.append({'stage':'matrix_reduction_and_all_32_entry_verifications','seconds':time.perf_counter()-begin})
    result={'complete':True,'total_seconds_including_verification':time.perf_counter()-start,'stages':stages,'stats':stats,
      'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'symbolic_variables':['A','x','y'],
      'boundary_color_evaluations':0,'separately_evaluated_seed_diagrams':0,'new_peripheral_contractions':2,
      'all_8_polynomials_equal':True,'all_32_matrix_entries_equal':True,'AWS_started':False,
      'distinct_annular_operators':len(operators),'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [HERE/'action.py',HERE/'run.py']},
      'reference_sha256':hashlib.sha256(raw).hexdigest()}
    write('result.json',result);print(json.dumps(result),flush=True)

if __name__=='__main__':main()
