#!/usr/bin/env python3
"""Bind retained original flux terms to compact fractions before transport."""
import json
from pathlib import Path
from certificate_lean_original_readback import decode,source_polynomial,add,mul

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'aj/bench/fixtures/8_11_born23_original_scalar_source.json'
OUTPUT=ROOT/'lean/JonesRec/Holonomic/Born23FluxTerms811.lean'


def atom(text, mass, degrees):return (text,mass,degrees)
def op(name,a,b):
    mass=a[1]+b[1] if name=='add' else a[1]*b[1]
    degree=tuple(max(x,y) if name=='add' else x+y for x,y in zip(a[2],b[2]))
    return (f'(.{name} {a[0]} {b[0]})',mass,degree)
def plus(a,b):return op('add',a,b)
def times(*args):
    if len(args)==1:return args[0]
    mid=len(args)//2
    return op('mul',times(*args[:mid]),times(*args[mid:]))
def power(a,n):return (f'(.pow {a[0]} {n})',a[1]**n,tuple(d*n for d in a[2]))
def integer(n):return atom(f'(.int ({n}))',abs(n),(0,0,0))
def minus(a,b):return plus(a,times(integer(-1),b))


def make_specs():
    v=atom('(.var 0)',1,(1,0,0));N=atom('(.var 1)',1,(0,1,0));X=atom('(.var 2)',1,(0,0,1))
    definitions={};aliases={}
    def define(name,e):
        definitions[name]=e[0];aliases[name]=atom(name,e[1],e[2]);return aliases[name]
    S=define('S',minus(power(v,2),integer(1)))
    T=define('T',minus(times(power(v,4),power(N,2)),integer(1)))
    C=define('C',minus(times(power(v,6),power(N,4)),integer(1)))
    J=define('J',minus(times(power(v,6),power(N,2)),integer(1)))
    R=define('R',minus(times(power(v,2),X),integer(1)))
    Y=define('Y',minus(X,times(power(v,2),power(N,2))))
    H=define('H',minus(times(power(v,4),power(N,2),X),integer(1)))
    A=define('A',minus(times(power(v,10),power(N,4)),integer(1)))
    Z=define('Z',minus(X,power(N,2)))
    V=define('V',minus(times(power(v,2),power(N,2)),integer(1)))
    def poly(terms):
        items=[times(integer(c),power(v,a),power(N,b),power(X,d)) for c,a,b,d in terms]
        while len(items)>1:items=[plus(items[i],items[i+1]) if i+1<len(items) else items[i] for i in range(0,len(items),2)]
        return items[0]
    Ps=define('Ps',poly([(-1,10,6,0),(1,6,4,1),(2,2,2,0),(-1,0,2,0),(-1,0,0,1)]))
    Qs=define('Qs',poly([(-2,16,8,0),(1,14,8,0),(1,14,6,1),(1,10,6,0),(3,8,4,0),(-1,6,4,1),(-2,6,4,0),(-2,6,2,1),(1,4,2,1),(-2,2,2,0),(1,0,2,0),(1,0,0,1)]))
    cases=[(61,0,0,2,times(integer(-1),X,A),times(power(v,6),T,C,power(N,2))),
           (63,0,1,2,times(integer(-1),A,Y,V),times(power(v,8),R,T,power(C,2),power(N,4))),
           (63,0,1,4,times(integer(-1),Z,A,Y,H),times(power(N,6),power(v,8),power(R,2),C,S)),
           (87,1,1,4,times(integer(-1),Z,power(A,2),Ps,H),times(power(N,4),power(v,4),power(R,2),power(C,2),power(S,2))),
           (99,2,1,4,times(integer(-1),Z,power(A,2),Qs,H),times(power(N,4),power(v,2),power(R,2),power(J,2),power(C,2),power(S,2)))]
    mnum=times(integer(-1),Y,H)
    mden=times(power(N,2),X,v,power(S,2))
    c0num=times(integer(-1),power(X,2),power(S,4),A)
    c0den=times(power(v,6),R,T,Y,C,H)
    cnums=[times(integer(-1),power(X,2),power(S,3),Z,A),
           times(integer(-1),power(X,2),power(S,2),Z,power(A,2),Ps),
           times(integer(-1),power(X,2),power(S,2),Z,power(A,2),Qs)]
    cdens=[times(power(N,2),power(v,6),power(R,2),Y,C,H),
           times(power(v,2),power(R,2),power(Y,2),power(C,2),H),
           times(power(R,2),power(Y,2),power(J,2),power(C,2),H)]
    mn=[times(mnum,integer(-1),v,R),times(mnum,integer(-1),Y,V),power(mnum,2)]
    md=[times(mden,power(S,2)),times(mden,v,power(N,2),X,C,power(S,2)),power(mden,2)]
    raw=[(times(c0num,mn[0]),times(c0den,md[0])),
         (times(c0num,mn[1]),times(c0den,md[1]))]
    raw += [(times(cnums[r],mn[2]),times(cdens[r],md[2])) for r in range(3)]
    return definitions,cases,raw


def main():
    source=json.loads(SOURCE.read_text())
    if source['variables'] != ['v','N','X1','X2','X3']:raise ValueError('Wrong source variables')
    definitions,cases,_=make_specs()
    lines=['import JonesRec.Holonomic.Born23CoefficientMoments811',
           'namespace JonesRec.Holonomic.Born23FluxTerms811',
           'open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811',
           'open Born23CoefficientMoments811','noncomputable section',
           'variable {K : Type*} [Field K]','set_option maxHeartbeats 0',
           'set_option maxRecDepth 100000','set_option exponentiation.threshold 100000000']
    lines += [f'def {name} : Expr 3 := {body}' for name,body in definitions.items()]
    checks=[]
    for index,row,col,term,num,den in cases:
        original=source['identities'][str(index)]['original_rational_terms'][term]
        def specialized(p):
            out={}
            for ex,c in source_polynomial(p,[0,1,2,3]).items():out[ex[:3]]=out.get(ex[:3],0)+c
            return {k:c for k,c in out.items() if c}
        np,dp=[specialized(original[k]) for k in ('numerator','denominator')]
        n,d=decode(num[0],3,definitions),decode(den[0],3,definitions)
        assert not add(mul(np,d),{k:-c for k,c in mul(n,dp).items()}),(index,term)
        def stats(p):
            if any(int(c)!=1 for _,_,c in p):raise ValueError('Nonintegral original source')
            return sum(abs(int(a)) for _,a,_ in p),tuple(max((ex[j] for ex,_,_ in p),default=0) for j in range(3))
        nm,nd=stats(original['numerator']);dm,dd=stats(original['denominator'])
        bound=max(max(nd[j]+den[2][j],num[2][j]+dd[j]) for j in range(3))+1
        height=nm*den[1]+num[1]*dm;base=1<<max(1,height.bit_length())
        name=f'R{row}C{col}T{term}'
        lines += ['',f'namespace {name}',f'def numerator : Expr 3 := {num[0]}',f'def denominator : Expr 3 := {den[0]}',
             f'def nx : Expr 3 := substitute sigmaX (originalNumerator {row} {col} {term})',
             f'def dx : Expr 3 := substitute sigmaX (originalDenominator {row} {col} {term})',
             'def crossCircuit : Expr 3 := .add (.mul nx denominator) (.mul (.int (-1)) (.mul numerator dx))',
             'theorem cross_binding (v N X : K) :',
             f'    eval ![v,N,X,1] (originalNumerator {row} {col} {term}) * eval ![v,N,X] denominator =',
             f'    eval ![v,N,X] numerator * eval ![v,N,X,1] (originalDenominator {row} {col} {term}) := by',
             '  apply sub_eq_zero.mp',
             f'  have hc := check_sound crossCircuit {bound} {base} [{base}] 0 (by decide) ![v,N,X]',
             '  simpa only [crossCircuit,eval,nx,dx,eval_at_x,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc',
             'theorem denominator_ne (v N X : K) (h : Regular v N X) : eval ![v,N,X] denominator ≠ 0 := by',
             '  simp only [denominator,S,T,C,J,R,eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,',
             '    Matrix.head_cons,Matrix.tail_cons,Int.cast_neg,Int.cast_one,mul_one,← sub_eq_add_neg]',
             '  apply_rules [h.v_ne,h.N_ne,h.quantum,h.color2,h.odd,h.color3,h.self,mul_ne_zero,pow_ne_zero]',
             'theorem fraction_binding (v N X : K) (h : Regular v N X) :',
             f'    originalTerm v N X {row} {col} {term} = eval ![v,N,X] numerator / eval ![v,N,X] denominator := by',
             f'  have hd := Born23ScalarGuards811.N{index}.original_denominators_ne v N X h {term}',
             f'  change eval ![v,N,X,1] (originalDenominator {row} {col} {term}) ≠ 0 at hd',
             '  exact (div_eq_div_iff hd (denominator_ne v N X h)).2 (cross_binding v N X)',
             '#print axioms cross_binding','#print axioms denominator_ne','#print axioms fraction_binding',f'end {name}']
        checks.append({'source_index':index,'term_index':term,'degree_guard':bound,'base':base})
    lines+=['end','end JonesRec.Holonomic.Born23FluxTerms811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    print(json.dumps({'module':str(OUTPUT),'checks':checks,'kernel_build_passed':False,'ann_all_proved':False}))


if __name__=='__main__':main()
