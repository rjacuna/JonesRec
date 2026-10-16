"""Freeze saved presentations and independent references; never evaluate a knot."""
import gzip,hashlib,json,runpy,sqlite3,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import digest
from le_geometry import peripheral,as_curve
from slide_geometry import slide
from k811_longitude_first_jet import basis
from figure_eight_fused_residual import diagram_record
import structural_burden as B

KNOTS=('3_1','4_1','5_1','5_2','6_1')
REFERENCES={'3_1':'stored_A_longitude_3_1_8d9a8eb7d8fb3f49.json',
 '4_1':'stored_A_longitude_4_1_f0b1dade9e84d478.json',
 '5_1':'stored_A_longitude_5_1_08cb1c8329a85752.json',
 '5_2':'stored_A_longitude_5_2_6d69da527daaefa8.json',
 '6_1':'stored_A_longitude_6_1_bde51964dbef54a5.json'}

def read(path):
    raw=path.read_bytes();return json.loads(gzip.decompress(raw) if path.suffix=='.gz' else raw)

def main():
    destination=Path(sys.argv[1]);lookup={}
    for filename in ('out/skein_longitude.sqlite','out/longitude_cli.sqlite','out/longitude_regression/facts.sqlite'):
        with sqlite3.connect((ROOT/filename).as_uri()+'?mode=ro',uri=True) as db:
            for task,payload in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='diagram'"):
                spec=json.loads(payload);geometry=spec.get('design',{}).get('geometry')
                if geometry:
                    lookup.setdefault(digest(geometry),[]).append((spec,{'store':filename,'task':task}))
    families=[]
    for name in KNOTS:
        ref_path=ROOT/'aj/data'/REFERENCES[name];ref=read(ref_path)
        geo=ref['design']['geometry'];p,b=geo['presentation'];rank=(p+1)//2
        curves={'U':peripheral(p,b,0)[0],'V':peripheral(p,b,1)[0]};curves.update(zip(('left','right'),slide(p,b)))
        selection={}
        if name in ('5_2','6_1'):
            path=ROOT/('research/burden_expanded_52_20261015/final.json.gz' if name=='5_2' else 'research/burden_minimum_20261015/6_1/polished.json.gz')
            records=read(path);assert records['complete']
            for row in records['records']:
                base=row['baseline_spec'];selected=row['selected_spec']
                B.replay_moves(base,row['selected_moves'],selected)
                selection[row['diagram'],row['core_power']]={'spec':selected,'baseline':base,'moves':row['selected_moves'],
                    'expected_polynomial':row.get('polynomial',row.get('merged_polynomial')),
                    'provenance':{'file':str(path.relative_to(ROOT)),'sha256':hashlib.sha256(path.read_bytes()).hexdigest()}}
        plans=[]
        for side,points in curves.items():
            for j in range(rank if side in ('U','V') else 2*rank-2):
                geometry=diagram_record([as_curve(points)]+basis(j))
                if (side,j) in selection:
                    item=selection[side,j];assert digest(item['baseline']['design']['geometry'])==digest(geometry)
                else:
                    candidates=lookup.get(digest(geometry),[])
                    if not candidates:raise ValueError(f'No saved presentation for {name} {side}:{j}')
                    spec,origin=min(candidates,key=lambda pair:(B.profile(pair[0])['crossings'],B.profile(pair[0])['peak_cut'],B.profile(pair[0])['cut_area'],digest(pair[0])))
                    item={'spec':spec,'baseline':spec,'moves':[],'provenance':origin}
                plans.append(dict(item,side=side,power=j))
        families.append({'knot':name,'rank':rank,'geometry':geo,'plans':plans,
            'operator':ref['design']['stored_A'],'honest_J2':ref['design']['calibration']['honest_J2'],
            'handedness':('mirror' if ref['design']['calibration']['mirror'] else 'plain') if 'explicit' in ref['design']['calibration'].get('justification','') else None,
            'reference_matrices':{k:ref['matrix_source'][k] for k in ('U','V')},
            'reference_forward':ref['forward_action'],'reference_file':str(ref_path.relative_to(ROOT)),
            'reference_sha256':hashlib.sha256(ref_path.read_bytes()).hexdigest()})
        print(name,'frozen inputs',len(plans),flush=True)
    bundle={'schema':'jonesrec-frozen-full-benchmark-v1','knots':list(KNOTS),'families':families,'new_plan_search_allowed':False,'Hhat_allowed':False}
    raw=(json.dumps(bundle,sort_keys=True,separators=(',',':'))+'\n').encode()
    destination.parent.mkdir(parents=True,exist_ok=True)
    with destination.open('xb') as f:f.write(gzip.compress(raw,mtime=0))
    print('FROZEN',digest(bundle),flush=True)

if __name__=='__main__':main()
