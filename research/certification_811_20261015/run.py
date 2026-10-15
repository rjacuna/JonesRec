"""Enhanced 8_11: durable U first, then V, then direct stored-A certification.

Rerun to recover committed packed frontiers and columns. No Hhat-only proof.
"""
import argparse,gzip,hashlib,json,runpy,shutil,sys
from fractions import Fraction
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'twobridge'))
sys.path.insert(0,str(ROOT/'research/preparation_811_20261015'))
import prepare_shared as P
import structural_burden as B
from skein_store import Store,digest
from matrix_inputs import slide_rows,as_y_polynomial
from status import export_atomic
from quantum_longitude import K,t,SlideReducer
from k811_longitude_first_jet import product_jet
from trefoil_pipeline import encode_matrix
from annihilation_inputs import stored_operator
from annihilation_checks import implementation_manifest,preserve_sources
D=ROOT/'out/certification_811_20261015'
load=lambda p:json.loads(gzip.decompress(p.read_bytes()))

def publish(name,value):
    export_atomic(HERE/name,(json.dumps(value,sort_keys=True,indent=2)+'\n').encode())

def inputs():
    before=load(ROOT/'research/burden_62_811_20261015/8_11_envelope.json.gz')['records']
    refined=load(ROOT/'research/burden_62_811_20261015/8_11_refined.json.gz')['records']
    out=[]
    for name in ('U','V'):
        for j in range(14):
            source=next(r for r in before if (r['diagram'],r['core_power'])==(name,j))
            chosen=next(r for r in refined if (r['diagram'],r['core_power'])==(name,j))
            spec=dict(chosen['selected_spec'],order=list(reversed(chosen['selected_spec']['order'])))
            moves=chosen.get('selected_moves',chosen.get('envelope_move_path',source['certificate']['moves']))
            B.replay_moves(source['source_spec'],moves,spec)
            out.append({'diagram':name,'power':j,'source_spec':source['source_spec'],
                        'spec':spec,'moves':moves})
    return out

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--through',choices=['U','V','A'],default='A')
    args=ap.parse_args();D.mkdir(parents=True,exist_ok=True)
    master=Store(D/'family.sqlite');sources=P.source_identity();rows=inputs()
    bundle=ROOT/'research/preparation_811_20261015/results.json.gz'
    pilot=load(ROOT/'research/narrow_811_20261015/pilot.json.gz')['families']['19']
    geo={'knot':'8_11','presentation':[27,19],'reflect_z':True,
         'geometry_scope':'previously verified marked b(27,19) family; trusted geometric identification'}
    design={'schema':'enhanced-811-U-first-direct-A-v1','sources':sources,
            'driver_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'inputs':rows,'slides_sha256':hashlib.sha256(bundle.read_bytes()).hexdigest(),
            'geometry':geo,'source_polygons':pilot['source_polygons'],
            'stored_A':stored_operator('8_11','A'),'Hhat_only':False}
    task='8_11-certification-'+digest(design)
    master.put(task,'input',0,design);master.put(task,'driver_source',0,Path(__file__).read_text())
    publish('launch.json',dict(design,task=task));print('PINNED',task,'A',design['stored_A']['revision'],flush=True)
    # The portable bundle checks every input, marked move, source and polynomial hash.
    print('VERIFYING_SAVED_SLIDES',flush=True)
    relations,provenance=slide_rows(bundle);reducer=SlideReducer(14,relations)
    master.put(task,'slide_dependencies',0,provenance);print('SAVED_SLIDES_VERIFIED 52',flush=True)
    matrices={};dependencies={'slides':provenance}
    for name in ('U','V'):
        if name=='V':
            u=master.get(task,'matrix','U')
            if u is None or json.loads((HERE/'U.json').read_text())!=u:
                raise ValueError('durable published U required before V')
        saved=master.get(task,'matrix',name)
        if saved is None:
            columns=[]
            for row in (r for r in rows if r['diagram']==name):
                j=row['power'];label=f'{name}:{j}';worker=Store(D/f'{name}_{j:02d}.sqlite')
                if shutil.disk_usage(D).free<4*1024**3:
                    raise RuntimeError('less than 4 GiB free; stop before next column, checkpoints preserved')
                print('COLUMN_STARTED',label,flush=True)
                poly,result=P.evaluate(row['spec'],worker,sources=sources,
                    progress=lambda e:print(json.dumps(dict(e,diagram=name,power=j)),flush=True))
                dep={'task':result['task'],'sha256':digest(result),'store':str(worker.path),'spec_sha256':digest(row['spec'])}
                master.put(task,'prepared',label,dep);dependencies[label]=dep
                encoded=master.get(task,'column',label)
                if encoded is None:
                    reduced=reducer.reduce(as_y_polynomial(poly));encoded=[str(reduced[i]) for i in range(14)]
                    master.put(task,'column',label,encoded)
                from quantum_longitude import Y
                columns.append(Y({i:K(v) for i,v in enumerate(encoded)}))
                print('COLUMN_STORED',label,'packed',result['packed_updates'],'templates',result['template_updates'],flush=True)
            points=[tuple(Fraction(v) for v in point) for point in pilot['source_polygons'][name]]
            w=product_jet(points,0)[1](x=-2,y=-2)/6
            if w.denominator()!=1:raise ValueError('nonintegral framing')
            framing=int(w)+(name=='V')
            value=reducer.columns(columns)*(-K(t)**3)**(-framing)
            if P.source_identity()!=sources:raise ValueError('source changed')
            saved={'matrix':encode_matrix(value),'framing':framing,'dependencies':dict(dependencies),'rank':14,'launch':task}
            master.put(task,'matrix',name,saved)
        dependencies.update(saved['dependencies']);matrices[name]=saved
        publish(name+'.json',saved);print(name+'_STORED_AND_EXPORTED',HERE/(name+'.json'),flush=True)
        if args.through==name:return
    source={'U':matrices['U']['matrix'],'V':matrices['V']['matrix'],
            'framings':{n:matrices[n]['framing'] for n in matrices},'geometry':geo,'dependencies':dependencies}
    master.put(task,'matrices',0,source);publish('matrices.json',source)
    engine=runpy.run_path(str(ROOT/'twobridge/certify_knot.sage'))
    print('LONGITUDE_IDENTITIES_AND_CALIBRATION_STARTED',flush=True)
    forward,calibration=engine['forward'](source,'8_11',geo=geo)
    check_design={'schema':'automatic-stored-A-longitude-certificate-v1','geometry':geo,
                  'matrix_sha256':digest(source),'stored_A':design['stored_A'],'calibration':calibration,
                  'implementation':implementation_manifest(),'launch_task':task}
    key=digest(check_design);master.put(key,'input',0,check_design);preserve_sources(master,key,check_design['implementation'])
    master.put(key,'checker_source',0,engine['ENTRY_SOURCE'])
    print('DIRECT_A_CERTIFICATION_STARTED',key,flush=True)
    result=master.get(key,'checked_result',0)
    if result is None:
        result=engine['check'](forward,design['stored_A'],master,key)
        result.update(design=check_design,rank=14,matrix_source=source,forward_action=encode_matrix(forward))
        master.put(key,'checked_result',0,result)
    publish('A_certificate.json',result)
    engine['verify_export'](str(HERE/'A_certificate.json'),master)
    print('A_CERTIFIED_AND_INDEPENDENTLY_REPLAYED',flush=True)

if __name__=='__main__':main()
