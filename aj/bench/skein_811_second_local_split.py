"""Split unchanged polynomial proof declarations into independent kernel processes."""
import argparse,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('coordinate',type=int);a=ap.parse_args();c=a.coordinate
 p=ROOT/f'lean/JonesRec/Skein/K811PhysicalSecondLocal{c:02}Polynomial811.lean';s=p.read_text();ns=f'JonesRec.Skein.K811PhysicalSecondLocal{c:02}Polynomial811'
 head,body=s.split('\ntheorem ',1);body='theorem '+body;body=body.removesuffix('end '+ns+'\n');blocks=re.split(r'(?=^theorem )',body,flags=re.M);blocks=[b for b in blocks if b.strip()]
 paths=[]
 for i,k in enumerate(range(0,len(blocks),8)):
  q=p.with_name(f'K811PhysicalSecondLocal{c:02}PolynomialPart{i:02}811.lean');q.write_text(head+'\n'+''.join(blocks[k:k+8])+'end '+ns+'\n');paths.append(q)
 p.write_text('\n'.join('import '+str(q.relative_to(ROOT/'lean')).removesuffix('.lean').replace('/','.') for q in paths)+'\n')
 report=dict(coordinate=c,original_combined_source_sha256=hashlib.sha256(s.encode()).hexdigest(),unchanged_proof_declarations=len(blocks),chunks=len(paths),kernel_passed=False)
 (ROOT/f'out/qholo/skein_811_second_local{c:02}_split_export.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
if __name__=='__main__':main()
