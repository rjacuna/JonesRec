"""Recoverable 6_2 certification: slides, U publication, V, then Ahat; Hhat only on explicit request."""
import argparse,gzip,hashlib,json,runpy,sys
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
from sage.all import QQ,PolynomialRing
import prepare_shared as P
import structural_burden as B
from skein_store import Store,digest
from status import export_atomic
from matrix_inputs import as_y_polynomial
from quantum_longitude import K,t,x,SlideReducer
from k811_longitude_first_jet import product_jet
from annihilation_inputs import stored_operator,convert_trace
from annihilation_checks import implementation_manifest,preserve_sources
from certify_stored_annihilation import certify_h
from trefoil_pipeline import encode_matrix
from stage_guards import require_u_published

D=ROOT/'out/certification_62_20261015'
load=lambda p:json.loads(gzip.decompress(p.read_bytes()))

def publish(name,value):
    export_atomic(HERE/name,(json.dumps(value,sort_keys=True,indent=2)+'\n').encode())

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--through',choices=['U','H','V','A'],default='A');args=ap.parse_args()
    D.mkdir(parents=True,exist_ok=True);store=Store(D/'family.sqlite');sources=P.source_identity()
    code={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(HERE.glob('*.py'))}
    launch_key='6_2-certification-launch-'+digest({'sources':sources,'code':code})
    launch=store.get(launch_key,'input',0)
    if launch is None:
        launch={'sources':sources,'code':code,'stored_H':stored_operator('6_2','C'),'stored_A':stored_operator('6_2','A'),
                'scope':'mirror-corrected b(11,7); exact marked diagrams; geometric identification is an input assumption'}
        store.put(launch_key,'input',0,launch)
    for name,sha in code.items():store.put('6_2-research-sources','source',sha,(HERE/name).read_text())
    publish('launch.json',dict(launch,task=launch_key))
    print('PINNED',launch_key,'H',launch['stored_H']['revision'],'A',launch['stored_A']['revision'],flush=True)
    selected=load(HERE/'slides_local.json.gz')['records'];values={};deps={}
    def evaluate(name,j,spec,source,moves,expected=None):
        B.replay_moves(source,moves,spec)
        worker=Store(D/f'{name}_{j:02d}.sqlite')
        def progress(event):print(json.dumps(dict(event,diagram=name,power=j)),flush=True)
        poly,result=P.evaluate(spec,worker,sources=sources,progress=progress)
        if expected is not None and B.U.encode(poly)!=expected:raise ValueError('reference polynomial mismatch')
        dep={'task':result['task'],'sha256':digest(result),'store':str(worker.path),'spec_sha256':digest(spec)}
        store.put(launch_key,'prepared',f'{name}:{j}',dep);deps[f'{name}:{j}']=dep
        return as_y_polynomial(poly)
    for row in selected:
        name,j=row['diagram'],row['core_power']
        values[name,j]=evaluate(name,j,row['selected_spec'],row['source_spec'],row['selected_moves'],row['polynomial'])
    if set(values)!={(n,j) for n in ['left','right'] for j in range(10)}:raise ValueError('incomplete slides')
    rows={6+j:values['right',j]-values['left',j] for j in range(10)};reducer=SlideReducer(6,rows)
    store.put(launch_key,'slide_rows',0,{str(d):str(p) for d,p in rows.items()});print('SLIDES_VERIFIED 20; reducer rows 6..15',flush=True)
    original=load(ROOT/'research/burden_62_811_20261015/6_2_envelope.json.gz')['records']
    refined=load(ROOT/'research/burden_62_811_20261015/6_2_refined.json.gz')['records']
    geometry=load(ROOT/'research/narrow_62_20261015/presentation_family.json.gz')['families']['7']
    engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
    matrices={};framings={}
    def build(name):
        if name=='V':require_u_published(store,launch_key,HERE)
        saved=store.get(launch_key,'matrix',name)
        if saved is not None:
            deps.update(saved['dependencies']);publish(name+'.json',saved)
            matrices[name]=saved['matrix'];framings[name]=saved['framing'];print(name+'_STORED_REUSED',flush=True);return saved
        columns=[]
        for j in range(6):
            before=next(r for r in original if (r['diagram'],r['core_power'])==(name,j))
            candidate=next(r for r in refined if (r['diagram'],r['core_power'])==(name,j))
            # Reversed contraction orders were decisive in the 8_11 preparation.
            spec=dict(candidate['selected_spec'],order=list(reversed(candidate['selected_spec']['order'])))
            moves=candidate.get('selected_moves',candidate.get('envelope_move_path',before['certificate']['moves']))
            value=evaluate(name,j,spec,before['source_spec'],moves)
            reduced=reducer.reduce(value);columns.append(reduced)
            store.put(launch_key,'column',f'{name}:{j}',list(map(str,[reduced[i] for i in range(6)])))
            print(name+'_COLUMN_STORED',j,flush=True)
        points=[tuple(Fraction(v) for v in point) for point in geometry['source_polygons'][name]]
        w=product_jet(points,0)[1](x=-2,y=-2)/6
        if w not in QQ or w.denominator()!=1:raise ValueError('nonintegral framing')
        framing=int(w)+(name=='V');value=reducer.columns(columns)*(-K(t)**3)**(-framing)
        saved={'matrix':encode_matrix(value),'framing':framing,'dependencies':dict(deps),'rank':6,'launch':launch_key}
        if P.source_identity()!=sources:raise ValueError('source changed')
        store.put(launch_key,'matrix',name,saved)
        publish(name+'.json',saved)
        matrices[name]=saved['matrix'];framings[name]=framing
        print(name+'_STORED_AND_EXPORTED',HERE/(name+'.json'),flush=True)
        return saved
    build('U')
    if args.through=='U':return
    if args.through=='H':
        mirror,calibration=engine['calibrate'](matrices['U'],'6_2',geo={'presentation':[11,7]})
        T=PolynomialRing(QQ,'t').fraction_field();tt=T.gen();delta=-tt**2-tt**-2
        trace={'schema':'geometric-inverse-Habiro-trace-input-v1','knot':'6_2','presentation':[11,7],
               'U_polynomial_in_z':convert_trace(matrices['U'],mirror),'initial':list(map(str,[delta**i for i in range(6)])),
               'q':'t^-4','mirror':mirror,'calibration':calibration,'dependencies':dict(deps),
               'geometric_provenance_scope':launch['scope']}
        publish('trace.json',trace)
        hdesign={'schema':'6_2-U-first-Hhat-v1','trace':trace,'stored_H':launch['stored_H'],'implementation':implementation_manifest()}
        htask=digest(hdesign);store.put(htask,'input',0,hdesign);preserve_sources(store,htask,hdesign['implementation'])
        print('H_CERTIFICATION_STARTED',htask,flush=True)
        _,_,hcert=certify_h(trace,launch['stored_H'],store,htask)
        witness={'stored_H':launch['stored_H'],'left_multiplier':hcert['R'],'orbit_witness':hcert['orbit_witness'],'parent':htask}
        hrecord={'design':hdesign,'certificate':hcert}
        store.put(launch_key,'H_certificate',0,hrecord)
        publish('H_witness.json',witness);publish('H_certificate.json',hrecord)
        print('H_CERTIFIED_AND_STORED',HERE/'H_certificate.json',flush=True)
        if args.through=='H':return
    build('V')
    geo={'knot':'6_2','presentation':[11,7],'reflect_z':True,'geometry_scope':launch['scope']}
    combined={'U':matrices['U'],'V':matrices['V'],'framings':framings,'geometry':geo,'dependencies':dict(deps)}
    publish('matrices.json',combined);store.put(launch_key,'matrices',0,combined)
    if args.through=='V':return
    design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':geo,
            'matrix_sha256':digest(combined),'stored_A':launch['stored_A'],'calibration':None,
            'implementation':implementation_manifest(),'launch_task':launch_key}
    print('LONGITUDE_CERTIFICATION_STARTED',flush=True)
    forward,calibration=engine['forward'](combined,'6_2',geo=geo)
    design['calibration']=calibration;task=digest(design);store.put(task,'input',0,design)
    result=engine['check'](forward,launch['stored_A'],store,task)
    result.update(design=design,rank=6,matrix_source=combined,forward_action=encode_matrix(forward))
    store.put(task,'checked_result',0,result)
    publish('A_certificate.json',result)
    engine['verify_export'](str(HERE/'A_certificate.json'),store)
    print('A_CERTIFIED_AND_STORED',HERE/'A_certificate.json',flush=True)

if __name__=='__main__':main()
