"""Check grouped conversion against the original rational-function formula."""
from pathlib import Path
import argparse,gzip,hashlib,json,sys
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from matrix_inputs import as_y_polynomial
from quantum_longitude import K,t,x,Y
from structural_burden import U
rows=json.loads(gzip.decompress((ROOT/'research/burden_expanded_52_20261015/final.json.gz').read_bytes()))['records']
polys=[U.decode(r['polynomial']) for r in rows]
polys += [{}, {(-5,1,2,3):7,(-5,2,1,3):-7,(0,0,0,0):1}, {(-1,-2,0,2):3,(3,1,0,0):-5}]
for p in polys:
    old=Y(sum(K(c)*K(t)**a*K(x)**(b+bp)*Y.gen()**d for (a,b,bp,d),c in p.items()))
    assert as_y_polynomial(p)==old
path=Path(__file__).with_name('matrix_inputs.py')
result={'complete':True,'reference_cases':len(rows),'edge_cases':3,'grouped_conversion_equal_to_original':True,
        'converter_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
parser=argparse.ArgumentParser();parser.add_argument('--output',default=str(Path(__file__).with_name('conversion_verification.json')))
args=parser.parse_args()
with Path(args.output).open('x') as out:json.dump(result,out,indent=2)
print(json.dumps(result))
