"""Generate full trace-curve certificates, using polynomial four-term word states.

Sage proposes states and factors. Lean checks each transition over an arbitrary
commutative ring, plus the full word, symmetry and factorization identities.
No absolute-irreducibility claim is emitted. Horner expressions reduce type
inference cost. Each suffix proof is a separate theorem so larger words do
not duplicate a chain of local proof terms during elaboration.
"""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from riley import schubert_word
from sage.all import PolynomialRing,QQ
R=PolynomialRing(QQ,names=('x','z'));x,z=R.gens()

def step(c,is_a,e):
    a,b,d,h=c
    out=[-b,a+x*b,-h,d+x*h] if is_a else [(z-x*x)*b-d-x*h,x*b+h,a+x*b+x*d+z*h,-b]
    return out if e==1 else [x*v-w for v,w in zip(c,out)]

def hsum(d,v):
    items=sorted(((int(k),str(c)) for k,c in d.items() if c),reverse=True)
    if not items:return "0"
    top,ans=items[0]
    for k,c in items[1:]:
        gap=top-k
        power=v if gap==1 else v+"^"+str(gap)
        ans="("+ans+")*"+power+"+("+c+")"
        top=k
    if top:
        power=v if top==1 else v+"^"+str(top)
        ans="("+ans+")*"+power
    return ans

def literal(p):
    rows={}
    for (a,b),c in p.dict().items():
        assert c.denominator()==1
        rows.setdefault(int(a),{})[int(b)]=int(c)
    return hsum({a:hsum(d,"z") for a,d in rows.items()},"x")


def emit(p,q,label):
    w=schubert_word(p,q)
    states=[[R(1),R(0),R(0),R(0)]]
    for a,e in reversed(w): states.append(step(states[-1],a,e))
    c=states[-1]; assert c[1]==c[2]
    phi=c[0]+x*c[1]+(z-1)*c[3]
    factors=list(phi.factor())
    lines=['import JonesRec.Character.SchubertTrace','',
      '/-! Generated full trace equation. Every polynomial transition is checked. -/',
      'set_option maxHeartbeats 4000000','set_option maxRecDepth 8000','',
      f'namespace JonesRec.Character.Curves.{label}',
      'open Riley TwoGenerator SchubertTrace','']
    for i,c in enumerate(states):
        lines += [f'def state{i} {{R : Type*}} [CommRing R] (x z : R) : Coeff R :=',
                  '  !['+', '.join('('+literal(v)+' : R)' for v in c)+']','']
        if i:
            a,e=list(reversed(w))[i-1]
            token=f'({str(a).lower()}, {str(e==1).lower()})'
            lines += [f'theorem checked{i} {{R : Type*}} [CommRing R] (x z : R) :',
                      f'    step x x z {token} (state{i-1} x z) = state{i} x z := by',
                      '  ext i; fin_cases i <;>',
                      f'    dsimp [step, leftA, leftB, state{i-1}, state{i}] <;> ring','']
    n=len(w)
    word='['+', '.join(f'({str(a).lower()}, {str(e==1).lower()})' for a,e in w)+']'
    lines += ['theorem step_tail {R : Type*} [CommRing R] (x z : R)',
              '    (a : Bool × Bool) (w : List (Bool × Bool)) (c d : Coeff R)',
              '    (hc : coefficients x x z w=c) (hd : step x x z a c=d) :',
              '    coefficients x x z (a::w)=d := by',
              '  rw [coefficients, hc]', '  exact hd', '']
    lines += ['theorem suffix0 {R : Type*} [CommRing R] (x z : R) :',
              '    coefficients x x z [] = state0 x z := rfl', '']
    for i in range(1,n+1):
        suffix='['+', '.join(f'({str(a).lower()}, {str(e==1).lower()})' for a,e in w[-i:])+']'
        prev='['+', '.join(f'({str(a).lower()}, {str(e==1).lower()})' for a,e in (w[-i+1:] if i>1 else []))+']'
        token=f'({str(w[-i][0]).lower()}, {str(w[-i][1]==1).lower()})'
        lines += [f'theorem suffix{i} {{R : Type*}} [CommRing R] (x z : R) :',
                  f'    coefficients x x z {suffix} = state{i} x z := by',
                  f'  exact step_tail x z {token} {prev} (state{i-1} x z) (state{i} x z)',
                  f'    (suffix{i-1} x z) (checked{i} x z)', '']
    lines += [f'theorem normal_checked {{R : Type*}} [CommRing R] (x z : R) :',
              f'    normal {p} {q} x z = state{n} x z := by',
              f'  have hw : signedWord (schubertWord {p} {q}) = {word} := by decide +kernel',
              '  rw [normal, hw]', f'  exact suffix{n} x z', '',
              'theorem normal_symmetric {R : Type*} [CommRing R] (x z : R) :',
              f'    normal {p} {q} x z 1 = normal {p} {q} x z 2 := by rw [normal_checked]; rfl','',
              'def phi {R : Type*} [CommRing R] (x z : R) : R :=', '  '+literal(phi),'',
              'theorem equation_eq {R : Type*} [CommRing R] (x z : R) :',
              f'    SchubertTrace.equation {p} {q} x z = phi x z := by',
              f'  simp [SchubertTrace.equation, normal_checked, state{n}, phi]; ring','']
    for i,(f,e) in enumerate(factors):
        lines += [f'def factor{i} {{R : Type*}} [CommRing R] (x z : R) : R :=','  '+literal(f),'']
    product=' * '.join(f'(factor{i} x z)^{e}' for i,(f,e) in enumerate(factors))
    lines += ['theorem factorization {R : Type*} [CommRing R] (x z : R) :',
              f'    phi x z = {product} := by',
              '  simp only [phi, '+', '.join(f'factor{i}' for i in range(len(factors)))+']; ring','',
              f'end JonesRec.Character.Curves.{label}',
              f'#print axioms JonesRec.Character.Curves.{label}.normal_symmetric',
              f'#print axioms JonesRec.Character.Curves.{label}.equation_eq',
              f'#print axioms JonesRec.Character.Curves.{label}.factorization','']
    end = lines.index(f'end JonesRec.Character.Curves.{label}')
    assert phi(z=2)==1
    extra = [
        'theorem phi_at_two {R : Type*} [CommRing R] (x : R) : phi x 2=1 := by',
        '  simp only [phi]; ring', '',
        'theorem full_trace_set {K : Type*} [Field K] [IsAlgClosed K] (x z : K) :',
        f'    (∃ ρ : Presentations.SchubertGroup {p} {q} →* SL2 K,',
        '      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧',
        '      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*',
        '        (ρ (PresentedGroup.of false) : Mat K))=z) ↔',
        '      phi x z=0 ∨ z=x^2-2 := by',
        f'  simpa only [equation_eq] using SchubertTrace.character_trace_set {p} {q} normal_symmetric x z', '']
    if phi(z=1)==0:
        extra += ['theorem trefoil_line {R : Type*} [CommRing R] (x : R) : phi x 1=0 := by',
                  '  simp only [phi]; ring', '']
    else:
        extra += ['theorem trefoil_parabolic_point_rejected : phi (2:ℚ) 1 ≠ 0 := by',
                  '  norm_num [phi]', '']
    lines[end:end] = extra
    lines += [f'#print axioms JonesRec.Character.Curves.{label}.full_trace_set']
    data=dict(p=p,q=q,word_length=len(w),terms=len(phi.dict()),
              variables=['meridian_trace_x','product_trace_z'],
              convention='w A = B w; x=tr(A)=tr(B); z=tr(AB)',
              coefficients=[[int(a),int(b),int(v)] for (a,b),v in sorted(phi.dict().items())],
              factors=[dict(power=int(e),coefficients=[[int(a),int(b),int(v)] for (a,b),v in sorted(f.dict().items())]) for f,e in factors],
              factor_z_degrees=[int(f.degree(z)) for f,e in factors],
              absolute_irreducibility_proved=False)
    return '\n'.join(lines),data

if __name__=='__main__':
    out=ROOT/'lean/JonesRec/Character/Curves';out.mkdir(exist_ok=True)
    data={}
    for p,q,label in [(27,5,'K96'),(45,19,'K923'),(27,17,'K811')]:
        source,row=emit(p,q,label)
        (out/(label+'.lean')).write_text(source)
        data[label]=row
        print(label,row['terms'],'terms,',row['factor_z_degrees'],'factor z-degrees',flush=True)
    (ROOT/'aj/data/character_curves.json').write_text(json.dumps(data,indent=2)+'\n')
