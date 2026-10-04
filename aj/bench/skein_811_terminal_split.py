"""Split large terminal local product elaboration into bounded kernel units.
Preserve exact statements and proofs, changing only module boundaries.
"""
import argparse,pathlib,re,json,hashlib
R=pathlib.Path(__file__).resolve().parents[2]
def pin(p):b=p.read_bytes();return dict(path=str(p.relative_to(R)),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def main():
 a=argparse.ArgumentParser();a.add_argument('stem',choices=['OldFlux','First','Quotient']);a.add_argument('column',type=int);a.add_argument('--chunk',type=int,default=4);x=a.parse_args();assert x.chunk>0
 m=f'K811PhysicalTerminal{x.stem}{x.column:02d}';p=R/f'lean/JonesRec/Skein/{m}.lean';text=p.read_text();body_start=text.index('\n',text.index('set_option linter.unusedSimpArgs false'))+1;tail=text.rindex('\nend\nend ');head=text[:body_start];body=text[body_start:tail];blocks=re.split(r'(?=^def |^theorem |^#print axioms )',body,flags=re.M);defs=[];groups={};assembly=[];group=None
 for b in blocks:
  if not b.strip():continue
  if b.startswith('def '):defs.append(b);continue
  if b.startswith('theorem '):
   name=re.match(r'theorem (\w+)',b)[1];mm=re.match(r'(?:Fn|Fd|Sn|Sd|En|Ed|Pn|Pd|q|s)(\d+)_(?:source|ne)$',name)or re.match(r'product(\d+)$',name);group=int(mm[1])//x.chunk if mm else None
  (assembly if group is None else groups.setdefault(group,[])).append(b)
 ns=re.search(r'^namespace (.+)$',head,re.M)[1];footer=f'\nend\nend {ns}\n';config=head[head.index('namespace '):];imports=head[:head.index('namespace ')];dp=p.with_name(m+'Data.lean');dp.write_text(imports+config+''.join(defs)+footer)
 products=[]
 for g,bs in sorted(groups.items()):
  mp=p.with_name(m+f'Products{g:02d}.lean');mp.write_text(f'import JonesRec.Skein.{m}Data\n'+config+''.join(bs)+footer);products.append(mp)
 backup=R/f'out/qholo/{m}_unsplit_source.lean.txt';assert not backup.exists();backup.write_text(text)
 p.write_text(f'import JonesRec.Skein.{m}Data\n'+''.join(f'import JonesRec.Skein.{q.stem}\n'for q in products)+config+''.join(assembly)+footer)
 out=R/f'out/qholo/skein_811_terminal_{x.stem.lower()}{x.column:02d}_split_manifest.json';out.write_text(json.dumps(dict(schema='811.terminal.local.products.module.split.v1',original=pin(backup),data=pin(dp),product_modules=list(map(pin,products)),assembly=pin(p),producer=pin(pathlib.Path(__file__).resolve()),chunk=x.chunk,statements_and_proofs_preserved=True,kernel_checked=False),indent=2)+'\n');print(out)
if __name__=='__main__':main()
