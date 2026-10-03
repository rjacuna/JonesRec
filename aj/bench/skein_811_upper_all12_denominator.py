"""Exact preserved-leaf diagnostic of actual upper12; no Ann assertion."""
import ast,hashlib,json,re,math
from fractions import Fraction
from pathlib import Path
from skein_811_lower_coefficients import plus,times,scale,power,divide,one,variables
ROOT=Path(__file__).resolve().parents[2]
def polynomial_defs(path):
 defs={}
 def walk(n):
  if isinstance(n,ast.Constant) and type(n.value)is int:return scale(one,Fraction(n.value))
  if isinstance(n,ast.Name):return (variables|defs)[n.id]
  if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):return scale(walk(n.operand),-1)
  if isinstance(n,ast.BinOp):
   if isinstance(n.op,ast.Add):return plus(walk(n.left),walk(n.right))
   if isinstance(n.op,ast.Mult):return times(walk(n.left),walk(n.right))
   if isinstance(n.op,ast.Pow) and isinstance(n.right,ast.Constant):return power(walk(n.left),n.right.value)
  raise ValueError(ast.dump(n))
 for name,raw in re.findall(r'^def ((?:poly|etaNumerator|etaDenominator)\w*) \(v N Y Z : K\) : K := ([^\n]+)$',path.read_text(),re.M):
  raw=re.sub(r': (K|ℕ)','',raw);raw=re.sub(r'((?:poly|etaNumerator|etaDenominator)\w*) v N Y Z',r'\1',raw).replace('^','**');defs[name]=walk(ast.parse(raw,mode='eval').body)
 return defs

def exprpoly(raw):
 tokens=re.findall(r'\.(?:int|var|add|mul|pow)|-?\d+|[()]',raw);pos=0
 def parse():
  nonlocal pos
  if tokens[pos]=='(':
   pos+=1;x=parse();assert tokens[pos]==')';pos+=1;return x
  op=tokens[pos];pos+=1
  if op in ['.int','.var']:
   if tokens[pos]=='(':
    pos+=1;n=int(tokens[pos]);pos+=1;assert tokens[pos]==')';pos+=1
   else:n=int(tokens[pos]);pos+=1
   return scale(one,n) if op=='.int' else [variables['v'],variables['N'],one][n]
  a=parse()
  if op=='.pow':n=int(tokens[pos]);pos+=1;return power(a,n)
  b=parse();return plus(a,b) if op=='.add' else times(a,b)
 out=parse();assert pos==len(tokens);return out

def main():
 p=ROOT/'out/holonomic_source/parallel_811/actual_physical_e0_pullback_char0_recipe.json';blob=p.read_bytes();assert hashlib.sha256(blob).hexdigest()=='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff';packet=json.loads(blob)
 src=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondPrimitiveTopCoefficients811/Data.lean';defs=polynomial_defs(src)
 targets={int(j):(defs[a],defs[b]) for j,a,b in re.findall(r'^def targetValue(\d+) \(v N Z : K\) : K := (poly\d+) v N 1 Z/(poly\d+) v N 1 Z',src.read_text(),re.M)}
 rec=ROOT/'lean/JonesRec/Holonomic/TerminalFirstRecipes811.lean';rd={n:exprpoly(raw) for n,raw in re.findall(r'^def (original(?:Numerator|Denominator)(?:66|67|68|69|70)) : Expr 3 := ([^\n]+)$',rec.read_text(),re.M)}
 V,N,Z=[variables[k] for k in ['v','N','Z']];v2=power(V,2);n2=power(N,2)
 cnum=scale(plus(times(power(V,6),power(N,4)),scale(one,-1)),-1);cden=times(times(power(V,5),power(N,4)),plus(v2,scale(one,-1)))
 mnum=plus(times(power(V,6),power(N,4)),scale(one,-1));mden=times(power(V,9),power(N,6))
 hnum=times(times(v2,n2),plus(v2,scale(one,-1)));hden=mnum
 fnum=scale(times(times(plus(v2,scale(one,-1)),plus(one,times(v2,n2))),plus(times(times(v2,n2),Z),scale(one,-1))),-1);fden=times(times(V,plus(times(power(V,4),n2),scale(one,-1))),plus(times(times(power(V,4),n2),Z),scale(one,-1)))
 C=dict(packet['vectors']['original_C174_physical_row']);rels=[]
 for j in range(12):
  terms=[dict(role='canonical',numerator=targets[j][0],denominator=targets[j][1])]
  def add(role,n,d):terms.append(dict(role=role,numerator=times(fnum,n),denominator=times(fden,d)))
  if j//2 in [0,2]:
   add('mixed',mnum,mden);add('recovery66',scale(times(cnum,rd['originalNumerator66']),-1),times(cden,rd['originalDenominator66']))
  if j//2==3:
   for k in [67,69]:add('recovery'+str(k),scale(times(cnum,rd['originalNumerator'+str(k)]),-1),times(cden,rd['originalDenominator'+str(k)]))
  if j//2==5:
   add('child',hnum,hden)
   for k in [68,70]:add('recovery'+str(k),scale(times(cnum,rd['originalNumerator'+str(k)]),-1),times(cden,rd['originalDenominator'+str(k)]))
  fid=C.get(162+j)
  if fid is not None:
   cat=packet['literal_fraction_catalog'][fid]
   read=lambda ts:{tuple(e):Fraction(int(n),int(d)) for e,n,d in ts if int(n)}
   terms.append(dict(role='literal',numerator=scale(read(cat['numerator']),-1),denominator=read(cat['denominator'])))
  rels.append(dict(upper_slot=j,literal_C174_address=162+j,literal_fraction=fid,terms=terms))
 # Factor bank is the independently established original lattice-guard bank.
 fac=[N,V,plus(times(v2,N),scale(one,-1)),plus(times(v2,N),one),plus(times(times(power(V,4),n2),Z),scale(one,-1)),plus(scale(Z,2),scale(one,-1)),plus(times(power(V,3),n2),scale(one,-1)),plus(times(power(V,3),n2),one),plus(plus(one,scale(v2,-1)),times(power(V,4),n2)),plus(plus(plus(one,scale(n2,-1)),scale(times(v2,n2),-1)),times(power(V,4),power(N,4))),plus(times(power(V,4),n2),scale(one,-2)),plus(times(V,N),scale(one,-1)),plus(times(V,N),one),plus(V,scale(one,-1)),plus(V,one),plus(times(v2,n2),one),plus(times(v2,n2),scale(Z,-1))]
 def rows(d):return [[list(e),str(c.numerator),str(c.denominator)] for e,c in sorted(d.items())]
 for r in rels:
  maxp=[0]*len(fac)
  for t in r['terms']:
   rem=t['denominator'];ps=[]
   for k,f in enumerate(fac):
    n=0
    while (q:=divide(rem,f)) is not None:rem=q;n+=1
    ps.append(n);maxp[k]=max(maxp[k],n)
   assert set(rem)=={(0,0,0)};t['unit']=rem[(0,0,0)];t['factor_powers']=ps
  scalar=math.lcm(*(abs(t['unit'].numerator) for t in r['terms']));common=scale(one,scalar)
  for f,n in zip(fac,maxp):common=times(common,power(f,n))
  combined={}
  for t in r['terms']:
   m=scale(one,Fraction(scalar)/t['unit'])
   for f,n,k in zip(fac,maxp,t['factor_powers']):m=times(m,power(f,n-k))
   assert times(t['denominator'],m)==common
   combined=plus(combined,times(t['numerator'],m))
   t['original_numerator']=rows(t.pop('numerator'));t['original_denominator']=rows(t.pop('denominator'));t['common_multiplier']=rows(m);t['original_denominator_unit']=[str(t['unit'].numerator),str(t.pop('unit').denominator)]
  assert not combined,('upper mismatch',r['upper_slot'],len(combined))
  r['common_denominator']=rows(common);r['factor_powers']=maxp;r['exact_zero']=True;r['max_common_denominator_degrees']=[max(e[i] for e in common) for i in range(3)]
 out={'schema':'811.upper.shared.factor.denominator.diagnostic.v1','source_pins':[{'path':str(x.relative_to(ROOT)),'sha256':hashlib.sha256(x.read_bytes()).hexdigest()} for x in [src,rec,p]],'factors':[rows(f) for f in fac],'relations':rels,'all12_exact_polynomial_zeros':True,'kernel_shared_denominator_transport_proved':False,'actual_color_row_proved':False,'ann_all_proved':False}
 dest=ROOT/'out/qholo/skein_811_upper_all12_denominator_diagnostic.json';dest.write_text(json.dumps(out,indent=2)+'\n');print('factor_count',len(fac));print('relations',[(r['upper_slot'],len(r['terms']),r['max_common_denominator_degrees']) for r in rels],flush=True)
if __name__=='__main__':main()
