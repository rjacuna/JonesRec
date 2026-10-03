"""Render pinned remaining local classes via reduced original rational-DAG nodes.

Every literal leaf denominator and nested divide numerator is an original
regularity obligation. Reduced denominators come only from raw products;
the final common denominator is assembled after this domain is established.
"""
import argparse
import hashlib
import json
from pathlib import Path
from certificate_811_physical_second_local_lean00 import balanced

ROOT=Path(__file__).resolve().parents[2]
MANIFEST=ROOT/'out/holonomic_source/parallel_811/actual_physical_e0_second_local_classes_manifest.json'
MANIFEST_PIN='8493370960e44b23da499b3f566365f68c1e9eac1ece26c4281387ddd7dd717b'
DEST=ROOT/'lean/JonesRec/Skein'
NS=None


def polynomial(rows):
    # Give each monomial its result type immediately. This prevents hundreds
    # of pending power/multiplication metavariables in a larger literal sum.
    terms=[]
    for ex,a,b in rows:
        if int(b)<=0:raise ValueError('positive rational coefficient denominator required')
        c=int(a);factors=[]
        if c!=1 or not any(ex) or b!='1':factors.append(f'({c} : K)' if b=='1' else f'(({c} : K)/({b} : K))')
        for name,n in zip(['v','N','Y','Z'],ex):
            if n:factors.append(name if n==1 else f'({name}^({n} : ℕ) : K)')
        terms.append('('+ '*'.join(factors)+' : K)')
    return balanced(terms,'+')


def main():
    global NS
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('coordinate',type=int);ap.add_argument('--check',action='store_true')
    args=ap.parse_args()
    if args.coordinate in [0,2]:raise ValueError('frozen 00/02 use their original renderers')
    mb=MANIFEST.read_bytes()
    if hashlib.sha256(mb).hexdigest()!=MANIFEST_PIN:raise ValueError('immutable class manifest changed')
    entry=next(r for r in json.loads(mb)['classes17'] if r['representative']==args.coordinate)
    ARTIFACT=Path(entry['certificate']['path']);PIN=entry['certificate']['sha256'];NS=f'K811PhysicalSecondLocal{args.coordinate:02d}'
    raw=ARTIFACT.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError('immutable local class source changed')
    data=json.loads(raw);nodes=data['rational_circuit_nodes'];terms=data['signed_final_terms']
    guards={g['polynomial']:g['exact_signed_factor_recipe'] for g in data['original_guard_inventory']}
    pp=lambda i:f'p{i} v N Y Z'
    ff=lambda i:f'f{i} v N Y Z'
    nn=lambda i:f'originalNode{i} v N Y Z'
    head=f'/-! Generated from original selected local class exact DAG SHA256 {PIN}. -/\n'
    files={};s='import Mathlib.Data.Fin.VecNotation\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.NormNum\nimport Mathlib.Algebra.CharP.Algebra\n\n'+head
    s+=f'namespace JonesRec.Skein.{NS}Data811\nnoncomputable section\nvariable {{K : Type*}} [Field K] [Algebra ℚ K]\nlocal instance : CharZero K := algebraRat.charZero K\nset_option linter.unusedVariables false\n'
    chunks={}
    for i,rows in enumerate(data['polynomial_catalog']):
        # Smaller separately elaborated literal blocks prevent one large
        # pending-metavariable queue; the exact integer polynomial is unchanged.
        if len(rows)>32:
            chunks['p'+str(i)]=[]
            for j,start in enumerate(range(0,len(rows),16)):
                name=f'p{i}part{j}';chunks['p'+str(i)].append(name)
                s+=f'\ndef {name} (v N Y Z : K) : K := {polynomial(rows[start:start+16])}\n'
            expr=balanced([name+' v N Y Z' for name in chunks['p'+str(i)]],'+')
        else:expr=polynomial(rows)
        s+=f'\ndef p{i} (v N Y Z : K) : K := {expr}\n'
    for i,rows in enumerate(data['named_denominator_factor_catalog']):s+=f'\ndef f{i} (v N Y Z : K) : K := {polynomial(rows)}\n'
    for r in nodes:
        k=r['kind'];i=r['id']
        if k=='integer':expr=str(r['value'])
        elif k=='integrated_monomial':expr=f'v^{2*r["power"]}*Y^{r["power"]}' if r['shifted'] else f'Y^{r["power"]}'
        elif k=='original_fraction':expr=f'({pp(r["raw_numerator"])})/({pp(r["raw_denominator"])})'
        else:expr=f'({nn(r["left"])})'+{'add':'+','multiply':'*','divide':'/'}[k]+f'({nn(r["right"])})'
        s+=f'\ndef originalNode{i} (v N Y Z : K) : K := {expr}\n'
    s+='\nstructure OriginalRegular (v N Y Z : K) : Prop where\n'
    for i in range(len(data['named_denominator_factor_catalog'])):s+=f'  atom{i} : {ff(i)} ≠ 0\n'
    for i in guards:s+=f'  originalGuard{i} : {pp(i)} ≠ 0\n'
    def vec(xs):return '!['+','.join(xs)+']'
    for name,exprs in [
        ('finalNumerators',[('-' if r['sign']==-1 else '')+'('+pp(nodes[r['node']]['reduced_numerator'])+')' for r in terms]),
        ('finalDenominators',[pp(nodes[r['node']]['reduced_denominator']) for r in terms]),
        ('finalQuotients',[pp(r['common_denominator_quotient']) for r in terms]),
        ('originalSignedTerms',[('-' if r['sign']==-1 else '')+'('+nn(r['node'])+')' for r in terms])]:
        s+=f'\ndef {name} (v N Y Z : K) : Fin {len(terms)} → K := {vec(exprs)}\n'
    s+='end\n'+f'end JonesRec.Skein.{NS}Data811\n';files[f'{NS}Data811.lean']=s
    s=f'import JonesRec.Skein.{NS}Data811\n\n'+head
    s+=f'namespace JonesRec.Skein.{NS}Polynomial811\nopen {NS}Data811\nvariable {{K : Type*}} [Field K] [Algebra ℚ K]\nlocal instance : CharZero K := algebraRat.charZero K\nset_option maxHeartbeats 2000000\n'
    def theorem(name,statement,indices):
        nonlocal s
        s+=f'\ntheorem {name} (v N Y Z : K) : {statement} := by\n'
        if indices:
            names=sorted(set(indices))
            expanded=names+[p for name in names for p in chunks.get(name,[])]
            s+='  unfold '+' '.join(expanded)+'\n'
        s+='  ring\n'+f'\n#print axioms {name}\n'
    for r in nodes:
        if 'raw_numerator' not in r:continue
        i=r['id'];n,d=r['reduced_numerator'],r['reduced_denominator'];q=r.get('cancellation_quotient')
        if q is None:raise ValueError('coordinate02 pilot unexpectedly has a canceled-zero node')
        if r['kind']=='original_fraction':rn,rd=pp(r['raw_numerator']),pp(r['raw_denominator'])
        else:
            a=nodes[r['left']];b=nodes[r['right']];an,ad=pp(a['reduced_numerator']),pp(a['reduced_denominator']);bn,bd=pp(b['reduced_numerator']),pp(b['reduced_denominator'])
            rn,rd={'multiply':(f'({an})*({bn})',f'({ad})*({bd})'),
                'add':(f'({an})*({bd})+({bn})*({ad})',f'({ad})*({bd})'),
                'divide':(f'({an})*({bd})',f'({ad})*({bn})')}[r['kind']]
        for part,left,target in [('num',rn,n),('den',rd,d)]:
            statement=f'{left} = ({pp(target)})*({pp(q)})'
            ids=['p'+str(j) for j in range(len(data['polynomial_catalog'])) if f'p{j} v ' in statement]
            theorem(f'node{i}_{part}',statement,ids)
    for i,r in guards.items():
        unit=int(r['unit_numerator']);den=int(r['unit_denominator'])
        if unit==0 or den<=0:raise ValueError('invalid nonzero rational guard unit')
        expressions=[f'({ff(f)})^{m}' for f,m in r['factors']]
        if unit!=1 or den!=1:expressions.insert(0,f'(({unit} : K)/({den} : K))')
        statement=f'{pp(i)} = '+balanced(expressions,'*')
        theorem(f'factor{i}',statement,['p'+str(i)]+['f'+str(f) for f,m in r['factors']])
    cd=data['common_denominator']['polynomial']
    theorem('factorCommon',f'{pp(cd)} = '+balanced([f'({ff(f)})^{m}' for f,m in data['common_denominator']['factors']],'*'),
        ['p'+str(cd)]+['f'+str(f) for f,m in data['common_denominator']['factors']])
    for i,r in enumerate(terms):
        d=nodes[r['node']]['reduced_denominator'];q=r['common_denominator_quotient']
        theorem(f'common{i}',f'({pp(d)})*({pp(q)}) = {pp(cd)}',['p'+str(j) for j in [d,q,cd]])
    sumexpr=[];sumids=[]
    for r in terms:
        n=nodes[r['node']]['reduced_numerator'];q=r['common_denominator_quotient'];sumids+=['p'+str(n),'p'+str(q)]
        sumexpr.append(('-' if r['sign']==-1 else '')+f'(({pp(n)})*({pp(q)}))')
    theorem('cleared_sum',balanced(sumexpr,'+')+' = 0',sumids)
    s+=f'end JonesRec.Skein.{NS}Polynomial811\n';files[f'{NS}Polynomial811.lean']=s
    from certificate_811_physical_second_selected_matrix_readback import polynomial_expression
    from certificate_811_physical_second_local_readback import parse
    palette=['N','v','v^2*N-1','v^2*N+1','v^4*N^2*Z-1','v^4*N^2*Y-1','v^2*Y-1','Y','N^2-Y','2*Z-1','Z','v^3*N^2-1','v^3*N^2+1','v*N-1','v*N+1']
    palette=list(map(polynomial_expression,palette))
    atom_map=[next(i for i,p in enumerate(palette) if parse(rows)==p) for rows in data['named_denominator_factor_catalog']]
    s=f'''import JonesRec.Skein.{NS}Polynomial811
import JonesRec.Holonomic.PhysicalSecondLocalAtoms811

namespace JonesRec.Skein.{NS}Guards811
open JonesRec.Holonomic
open {NS}Data811 {NS}Polynomial811
variable {{K : Type*}} [Field K] [Algebra ℚ K]\nlocal instance : CharZero K := algebraRat.charZero K

/-- Literal leaf denominators and nested divisors are proved before reduction.
The actual finite top is retained in its separate regularized source theorem. -/
theorem original_regular_at (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    OriginalRegular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hp := PhysicalSecondLocalAtoms811.regular_at v hv n k2 k3 hk
'''
    for i,gid in enumerate(atom_map):
        s+=f'  have h{i} : f{i} v (v^n) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by\n    simpa [f{i},PhysicalSecondLocalAtoms811.atom{gid},sub_eq_add_neg,add_comm,mul_assoc] using hp.a{gid}\n'
    s+='  constructor\n'
    for i in range(len(data['named_denominator_factor_catalog'])):s+=f'  · exact h{i}\n'
    def nz(xs):return balanced(xs,'@') # replaced below: multiplication proof follows exact balanced grouping
    def proof(xs):
        if not xs:return 'one_ne_zero'
        if len(xs)==1:return xs[0]
        h=len(xs)//2;return f'(mul_ne_zero {proof(xs[:h])} {proof(xs[h:])})'
    for i,r in guards.items():
        xs=[f'(pow_ne_zero {m} h{f})' for f,m in r['factors']]
        if int(r['unit_numerator'])!=1 or int(r['unit_denominator'])!=1:xs.insert(0,f'(by norm_num : (({r["unit_numerator"]}:K)/({r["unit_denominator"]}:K)) ≠ 0)')
        s+=f'  · rw [factor{i}]\n    exact {proof(xs)}\n'
    s+=f'\n#print axioms original_regular_at\nend JonesRec.Skein.{NS}Guards811\n';files[f'{NS}Guards811.lean']=s
    s=f'''import JonesRec.Skein.{NS}Guards811
import JonesRec.Holonomic.PhysicalSecondLocalRational
import Mathlib.Tactic.FinCases

namespace JonesRec.Skein.{NS}Assembly811
open JonesRec.Holonomic
open {NS}Data811 {NS}Polynomial811
open scoped BigOperators
variable {{K : Type*}} [Field K] [Algebra ℚ K]\nlocal instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000
'''
    for r in nodes:
        i=r['id'];n,d=r['reduced_numerator'],r['reduced_denominator']
        s+=f'\ntheorem node{i}_reduced (v N Y Z : K) (h : OriginalRegular v N Y Z) :\n    {nn(i)} = ({pp(n)})/({pp(d)}) ∧ {pp(d)} ≠ 0 := by\n'
        if r['kind'] in ['integer','integrated_monomial']:
            s+=f'  constructor <;> simp [originalNode{i},p{n},p{d}]\n'
        elif r['kind']=='original_fraction':
            q=r['cancellation_quotient'];rd=r['raw_denominator'];rn=r['raw_numerator']
            s+=f'  exact PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.originalGuard{rd}\n    (node{i}_num v N Y Z) (node{i}_den v N Y Z)\n'
        else:
            a=r['left'];b=r['right'];k=r['kind']
            s+=f'  have ha := node{a}_reduced v N Y Z h\n  have hb := node{b}_reduced v N Y Z h\n  rw [originalNode{i},ha.1,hb.1]\n'
            if k=='divide':
                bn=nodes[b]['reduced_numerator']
                s+=f'  exact PhysicalSecondLocalRational.divide_reduced _ _ _ _ _ _ _ ha.2 h.originalGuard{bn} hb.2\n'
            else:s+=f'  exact PhysicalSecondLocalRational.{"multiply" if k=="multiply" else "add"}_reduced _ _ _ _ _ _ _ ha.2 hb.2\n'
            s+=f'    (node{i}_num v N Y Z) (node{i}_den v N Y Z)\n'
    xs=[f'(pow_ne_zero {m} h.atom{f})' for f,m in data['common_denominator']['factors']]
    s+=f'\ntheorem common_nonzero (v N Y Z : K) (h : OriginalRegular v N Y Z) : {pp(cd)} ≠ 0 := by\n  rw [factorCommon]\n  exact {proof(xs)}\n'
    s+=f'\ntheorem original_signed_identity (v N Y Z : K) (h : OriginalRegular v N Y Z) :\n    (∑ i : Fin {len(terms)}, originalSignedTerms v N Y Z i)=0 := by\n'
    for r in terms:s+=f'  have hr{r["node"]} := node{r["node"]}_reduced v N Y Z h\n'
    s+=f'  have hb (i : Fin {len(terms)}) : finalDenominators v N Y Z i ≠ 0 := by\n    fin_cases i\n'
    for r in terms:s+=f'    · exact hr{r["node"]}.2\n'
    s+=f'  have hc (i : Fin {len(terms)}) : finalDenominators v N Y Z i*finalQuotients v N Y Z i = {pp(cd)} := by\n    fin_cases i\n'
    for i,r in enumerate(terms):s+=f'    · exact common{i} v N Y Z\n'
    s+=f'''  have hz : (∑ i : Fin {len(terms)}, finalNumerators v N Y Z i*finalQuotients v N Y Z i)=0 := by
    simpa [finalNumerators,finalQuotients,Fin.sum_univ_succ,add_assoc] using cleared_sum v N Y Z
  have hs := FirstFluxCommonDenominator.finite_sum
    (finalNumerators v N Y Z) (finalDenominators v N Y Z) (finalQuotients v N Y Z)
    ({pp(cd)}) hb (common_nonzero v N Y Z h) hc
  rw [hz,zero_div] at hs
  simpa [originalSignedTerms,finalNumerators,finalDenominators,Fin.sum_univ_succ,
    {','.join('hr'+str(r['node'])+'.1' for r in terms)},neg_div] using hs

theorem literal_coefficient_at [Algebra ℚ K] (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k2 k3 : ℕ) (hk : k2 < n) :
    (∑ i : Fin {len(terms)}, originalSignedTerms v (v^n) ((v^k2)^2) ((v^k3)^2) i)=0 :=
  original_signed_identity _ _ _ _ ({NS}Guards811.original_regular_at v hv n k2 k3 hk)

#print axioms common_nonzero
#print axioms original_signed_identity
#print axioms literal_coefficient_at
'''
    for r in nodes:s+=f'#print axioms node{r["id"]}_reduced\n'
    s+=f'end JonesRec.Skein.{NS}Assembly811\n';files[f'{NS}Assembly811.lean']=s
    for name,content in files.items():
        path=DEST/name
        if args.check:
            if path.read_text()!=content:raise ValueError('coordinate02 differs from exact renderer: '+name)
        elif not path.exists() or path.read_text()!=content:path.write_text(content)
    print(json.dumps(dict(pinned_source=PIN,rendered_paths=[str(DEST/n) for n in files],
        original_nodes=len(nodes),byte_regeneration=args.check)),flush=True)


if __name__=='__main__':main()
