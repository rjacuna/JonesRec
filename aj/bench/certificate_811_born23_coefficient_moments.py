#!/usr/bin/env python3
"""Kernel-check index independence and simple-pole moments of original terms."""
import json
from pathlib import Path
from certificate_lean_original_readback import source_polynomial, add, mul

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'aj/bench/fixtures/8_11_born23_original_scalar_source.json'
OUTPUT = ROOT / 'lean/JonesRec/Holonomic/Born23CoefficientMoments811.lean'


def mass(p):
    if any(int(d) != 1 for _, _, d in p):
        raise ValueError('Nonintegral circuit coefficient')
    return sum(abs(int(a)) for _, a, _ in p)


def main():
    source = json.loads(SOURCE.read_text())
    if source['schema'] != 'JonesRec.born23.scalar.original.snapshot.v1' or source['variables'] != ['v','N','X1','X2','X3']:
        raise ValueError('Unexpected immutable source schema or variables')
    lines = ['import JonesRec.Holonomic.Born23CoefficientRecipes811',
             'import JonesRec.Holonomic.Born23ScalarGuards811', '',
             'namespace JonesRec.Holonomic.Born23CoefficientMoments811',
             'open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811',
             'noncomputable section', 'variable {K : Type*} [Field K]',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000',
             'set_option exponentiation.threshold 100000000',
             'def sigmaX : Fin 4 → Expr 3 := ![.var 0,.var 1,.var 2,.int 1]',
             'def sigmaOne : Fin 4 → Expr 3 := ![.var 0,.var 1,.int 1,.int 1]',
             'theorem eval_at_x (v N X : K) (e : Expr 4) :',
             '    eval ![v,N,X] (substitute sigmaX e)=eval ![v,N,X,1] e := by',
             '  rw [eval_substitute]', '  congr 1', '  funext i',
             '  fin_cases i <;> simp [sigmaX,eval]',
             'theorem eval_at_one (v N X : K) (e : Expr 4) :',
             '    eval ![v,N,X] (substitute sigmaOne e)=eval ![v,N,1,1] e := by',
             '  rw [eval_substitute]', '  congr 1', '  funext i',
             '  fin_cases i <;> simp [sigmaOne,eval]',
             'theorem weighted_fraction {a b c d t u : K} (hb : b ≠ 0) (hd : d ≠ 0)',
             '    (he : a*d*t=c*b*u) : (a/b)*t=(c/d)*u := by',
             '  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]',
             '  apply (div_eq_div_iff hb hd).2',
             '  linear_combination he',
             'def pole : Expr 3 := .add (.mul (.pow (.var 0) 2) (.var 2)) (.int (-1))',
             'def poleOne : Expr 3 := .add (.pow (.var 0) 2) (.int (-1))', '']
    selected = [(61,0,0,8), (63,0,1,14), (87,1,1,14), (99,2,1,14),
                (63,0,1,17), (87,1,1,17), (99,2,1,17)]
    audits=[]
    for index,row,col,term in selected:
        p=source['identities'][str(index)]['original_rational_terms'][term]
        for key in ('numerator','denominator'):
            if any(int(d)!=1 for _,_,d in p[key]):
                raise ValueError('Nonintegral original circuit')
        def specialize(poly):
            out={}
            for ex,c in poly.items():
                k=ex[:3]
                out[k]=out.get(k,0)+c
            return {k:c for k,c in out.items() if c}
        nx,dx=[specialize(source_polynomial(p[key],[0,1,2,3])) for key in ('numerator','denominator')]
        def at_one(poly):
            out={}
            for ex,c in poly.items():
                k=ex[:2]+(0,)
                out[k]=out.get(k,0)+c
            return {k:c for k,c in out.items() if c}
        n1,d1=at_one(nx),at_one(dx)
        left,right=mul(nx,d1),mul(n1,dx)
        extra=0
        if term==17:
            left=mul(left,{(2,0,1):1,(0,0,0):-1})
            right=mul(right,{(2,0,0):1,(0,0,0):-1})
            extra=2
        assert not add(left,{k:-v for k,v in right.items()}),(index,term)
        def degrees(poly):return tuple(max((k[j] for k in poly),default=0) for j in range(3))
        nd,dd=degrees(nx),degrees(dx)
        bound=max(nd[j]+dd[j]+(extra if j==0 else int(term==17 and j==2)) for j in range(3))+1
        height=2*mass(p['numerator'])*mass(p['denominator'])*(2 if term==17 else 1)
        base=1<<max(1,height.bit_length())
        name=f'R{row}C{col}T{term}'
        lines += [f'namespace {name}',
            f'def nx : Expr 3 := substitute sigmaX (originalNumerator {row} {col} {term})',
            f'def dx : Expr 3 := substitute sigmaX (originalDenominator {row} {col} {term})',
            f'def n1 : Expr 3 := substitute sigmaOne (originalNumerator {row} {col} {term})',
            f'def d1 : Expr 3 := substitute sigmaOne (originalDenominator {row} {col} {term})']
        l='.mul nx d1';r='.mul n1 dx'
        if term==17:l=f'.mul ({l}) pole';r=f'.mul ({r}) poleOne'
        lines += [f'def crossCircuit : Expr 3 := .add ({l}) (.mul (.int (-1)) ({r}))',
             'theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by',
             f'  exact check_sound _ {bound} {base} [{base}] 0 (by decide) ![v,N,X]',
             'theorem cross_binding (v N X : K) :',
             f'    eval ![v,N,X,1] (originalNumerator {row} {col} {term}) *',
             f'      eval ![v,N,1,1] (originalDenominator {row} {col} {term})' + (' * (v^2*X-1)' if term==17 else '') + ' =',
             f'    eval ![v,N,1,1] (originalNumerator {row} {col} {term}) *',
             f'      eval ![v,N,X,1] (originalDenominator {row} {col} {term})' + (' * (v^2-1)' if term==17 else '') + ' := by',
             '  apply sub_eq_zero.mp', '  have hc := cross_zero v N X',
             '  simpa only [crossCircuit,eval,nx,dx,n1,d1,pole,poleOne,eval_at_x,eval_at_one,',
             '    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,',
             '    Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc',
             '#print axioms cross_binding']
        goal=f'originalTerm v N X {row} {col} {term}'
        other=f'originalTerm v N 1 {row} {col} {term}'
        if term==17:
            goal+=' * (v^2*X-1)'
            other+=' * (v^2-1)'
        lines += ['theorem fraction_binding (v N X : K) (h : Regular v N X)',
            '    (h1 : Regular v N 1) :',f'    {goal}={other} := by',
            f'  have hd := Born23ScalarGuards811.N{index}.original_denominators_ne v N X h {term}',
            f'  have hd1 := Born23ScalarGuards811.N{index}.original_denominators_ne v N 1 h1 {term}',
            f'  change eval ![v,N,X,1] (originalDenominator {row} {col} {term}) ≠ 0 at hd',
            f'  change eval ![v,N,1,1] (originalDenominator {row} {col} {term}) ≠ 0 at hd1',
            '  unfold originalTerm']
        if term==17:
            lines += ['  exact weighted_fraction hd hd1 (cross_binding v N X)']
        else:
            lines += ['  exact (div_eq_div_iff hd hd1).2 (cross_binding v N X)']
        lines += ['#print axioms fraction_binding',f'end {name}','']
        audits.append({'source_index':index,'term_index':term,'degree_guard':bound,'base':base})
    lines += ['end','end JonesRec.Holonomic.Born23CoefficientMoments811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    print(json.dumps({'module':str(OUTPUT),'cross_checks':audits,'kernel_build_passed':False,'ann_all_proved':False}))


if __name__=='__main__':main()
