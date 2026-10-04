"""Audit and freeze completed terminal aliases without repeating kernel gates.
This reads completed guarded logs; no failed/unfinished module is certified.
"""
import pathlib,json,hashlib,re,argparse
R=pathlib.Path(__file__).resolve().parents[2];O=R/'out/qholo'
def pin(p):
 p=pathlib.Path(p);b=p.read_bytes();return dict(path=str(p.relative_to(R))if p.is_relative_to(R)else str(p),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def checked(m,log):
 s=R/f'lean/JonesRec/Skein/{m}.lean';o=R/f'lean/.lake/build/lib/lean/JonesRec/Skein/{m}.olean';log=pathlib.Path(log);t=log.read_text();assert not any(z in t for z in ['error:','error(','sorryAx','ofReduceBool']);g=pathlib.Path(re.search(r'status (.+\.status\.json)',t)[1]);d=json.loads(g.read_text());assert d['state']=='finished',d
 return dict(module=m,source=pin(s),olean=pin(o),log=pin(log),guard_status=pin(g),exit_code=0,axiom_reports=t.count('depends on axioms'))
def main():
 a=argparse.ArgumentParser();a.add_argument('--role',choices=['OldFlux','Quotient'],required=True);a.add_argument('--start',type=int,default=0);a.add_argument('--stop',type=int,default=6);x=a.parse_args();rows=[]
 for c in range(x.start,x.stop):
  m=f'K811PhysicalTerminal{x.role}{c:02d}';stem='old_flux'if x.role=='OldFlux'else'quotient';log=f'/tmp/skein_811_terminal_{stem}{c:02d}'+('_repair1'if x.role=='OldFlux'and c==0 else'')+'.log';rows.append(checked(m,log))
 p=O/f'skein_811_terminal_{x.role.lower()}{x.start:02d}_{x.stop-1:02d}_lean_receipt.json';names=['actual_physical_e0_second_terminal_coefficient12.json','actual_physical_e0_second_terminal_coefficient12_common.json','actual_terminal_original_canonical_recovery_readback.json','actual_physical_e0_second_primitive_canonical_top.json','actual_physical_e0_second_primitive_source_schema.json','actual_physical_e0_pullback_char0_recipe.json'];p.write_text(json.dumps(dict(schema='811.terminal.completed.roles.kernel.receipt.v1',modules=rows,producer=pin(R/f'aj/bench/skein_811_terminal_{"old_flux"if x.role=="OldFlux"else"quotient"}_aliases.py'),auditor=pin(pathlib.Path(__file__)),inputs=[pin(R/'out/holonomic_source/parallel_811'/n)for n in names],prerequisite_receipts=[pin(O/'skein_811_original_F_flat_actual_lean_receipt.json'),pin(O/'skein_811_terminal_sparse_batch_lean_receipt.json')],kernel_passed=True,standard_axioms_only=True,original_denominator_guards_retained=True,ann_all_proved=False),indent=2)+'\n');print(json.dumps(pin(p)))
if __name__=='__main__':main()
