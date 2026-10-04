"""Split dense terminal quotient addition transport into opaque checked stages."""
import pathlib,re,sys
R=pathlib.Path(__file__).resolve().parents[2];c=int(sys.argv[1]);m=f'K811PhysicalTerminalQuotient{c:02d}';p=R/f'lean/JonesRec/Skein/{m}.lean';s=p.read_text();a=s.index('theorem source_role');b=s.index('#print axioms source_role',a);body=s[a:b];n=len(re.findall(r'  have e\d+ :=',body));assert n
(R/f'out/qholo/{m}_presplit_sums_source.lean.txt').write_text(s)
def ev(x):return f'({x} v N (N^2) Z)'
def chain(xs):
 out=xs[0]
 for x in xs[1:]:out=f'(congrArg₂ (fun a b : K => a+b) {out} {x})'
 return out
qs=' + '.join(ev(f'Pn{k}')+'/'+ev(f'Pd{k}')for k in range(n));ps=' + '.join('('+ev(f'Pn{k}')+'*'+ev(f'multiplier{k}')+')/'+ev('commonD')for k in range(n));haves='\n'.join(x for x in body.splitlines()if x.startswith('  have e'));head=s[:a]
for suffix,ty,proof in [('ProductSum',f'K811PhysicalTerminalSparse{c:02d}.quotientSparse v N (N^2) Z = '+qs,'  exact '+chain([f'(product{k} v N Z h)'for k in range(n)])),('FractionSum',qs+' = '+ps,haves+'\n  exact '+chain([f'e{k}'for k in range(n)]))]:
 name='product_sum'if suffix=='ProductSum'else'fraction_sum';q=p.with_name(m+suffix+'.lean');q.write_text(head+f'theorem {name} (v N Z : K) (h : UpperRegular v N Z) : '+ty+' := by\n'+proof+'\n#print axioms '+name+'\nend\nend JonesRec.Skein.'+m+'\n')
new=body[:body.index(' := by')+len(' := by')]+'''\n  rw [product_sum v N Z h, fraction_sum v N Z h]\n  simp only [← add_div]\n''';new+='  have et := Holonomic.FirstFluxCommonDenominator.fraction '+ev('targetN')+' '+ev('targetD')+' '+ev('targetMultiplier')+' '+ev('commonD')+' (targetD_ne v N Z h) (commonD_ne v N Z h) (target_clearing v N Z)\n  rw [et]\n  exact congrArg (fun x : K => x / commonD v N (N^2) Z) (numerator_sum v N Z)\n';s=s[:a]+new+s[b:];s='import JonesRec.Skein.'+m+'ProductSum\nimport JonesRec.Skein.'+m+'FractionSum\n'+s;p.write_text(s)
