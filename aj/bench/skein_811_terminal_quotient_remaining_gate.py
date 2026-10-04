"""Bounded quotient terminal columns with separate product and clearing modules."""
import pathlib,subprocess,json,hashlib
R=pathlib.Path(__file__).resolve().parents[2]
def pin(p):b=p.read_bytes();return dict(path=str(p.relative_to(R)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 receipts=[]
 for c in range(7,12):
  subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_split.py'),'Quotient',str(c),'--chunk','4'],check=True,cwd=R)
  subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_clearings_split.py'),'Quotient',str(c)],check=True,cwd=R)
  mp=R/f'out/qholo/skein_811_terminal_quotient{c:02d}_split_manifest.json';md=json.loads(mp.read_text());cm=R/f'out/qholo/skein_811_terminal_quotient{c:02d}_clearings_split_manifest.json';cd=json.loads(cm.read_text());md['product_modules'] +=[cd['data']]+cd['product_modules'];md['assembly']=cd['assembly'];md['clearing_split']=pin(cm);mp.write_text(json.dumps(md,indent=2)+'\n')
  subprocess.run(['python3',str(R/'aj/bench/skein_811_terminal_split_gate.py'),str(mp.relative_to(R))],check=True,cwd=R);receipts.append(pin(mp.with_name(mp.stem.replace('_manifest','_lean_receipt')+'.json')))
 p=R/'out/qholo/skein_811_terminal_quotient07_11_lean_receipt.json';p.write_text(json.dumps(dict(schema='811.terminal.quotient.remaining.kernel.receipt.v1',receipts=receipts,controller=pin(pathlib.Path(__file__).resolve()),kernel_passed=True,standard_axioms_only=True,terminal_coefficient_complete=False,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)),flush=True)
if __name__=='__main__':main()
