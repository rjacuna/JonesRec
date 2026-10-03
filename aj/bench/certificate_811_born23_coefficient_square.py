#!/usr/bin/env python3
"""Bind original scalar square-pole terms to the actual lower coefficient."""
import json
from pathlib import Path
from certificate_lean_original_readback import source_polynomial, add, mul

ROOT=Path(__file__).resolve().parents[2]
SCALAR=ROOT/'aj/bench/fixtures/8_11_born23_original_scalar_source.json'
LOWER=ROOT/'out/holonomic_source/parallel_811/actual_integrated_born23_flux_factors.json'
OUTPUT=ROOT/'lean/JonesRec/Holonomic/Born23CoefficientSquare811.lean'


def specialize(encoded, keep_x):
    out={}
    for ex,c in source_polynomial(encoded,[0,1,2,3]).items():
        key=ex[:2]+(ex[2] if keep_x else 0,)
        out[key]=out.get(key,0)+c
    return {k:c for k,c in out.items() if c}


def stats(encoded, keep_x):
    if any(int(d)!=1 for _,_,d in encoded):
        raise ValueError('Nonintegral original coefficient')
    mass=sum(abs(int(a)) for _,a,_ in encoded)
    deg=tuple(max((int(ex[j]) for ex,_,_ in encoded),default=0) if j<2 or keep_x else 0 for j in range(3))
    return mass,deg


def main():
    scalar=json.loads(SCALAR.read_text());lower=json.loads(LOWER.read_text())
    if scalar['schema'] != 'JonesRec.born23.scalar.original.snapshot.v1' or scalar['variables'] != ['v','N','X1','X2','X3']:
        raise ValueError('Unexpected immutable source schema or variables')
    if [r['original_record_index'] for r in lower['records']] != [15,21,24]:
        raise ValueError('Unexpected original lower records')
    lines=['import JonesRec.Holonomic.Born23CoefficientMoments811',
           'import JonesRec.Holonomic.Born23LowerCancellation811',
           'namespace JonesRec.Holonomic.Born23CoefficientSquare811',
           'open Recon.PolynomialCircuit Born23CoefficientRecipes811 Born23FluxFactors811',
           'open Born23CoefficientMoments811', 'noncomputable section',
           'variable {K : Type*} [Field K]', 'set_option maxHeartbeats 0',
           'set_option maxRecDepth 100000','set_option exponentiation.threshold 100000000','']
    audits=[]
    for row,index in enumerate((63,87,99)):
        term=scalar['identities'][str(index)]['original_rational_terms'][18]
        orig=lower['records'][row]['original_selected_coefficients']['12']['original']
        nx,dx=[specialize(term[k],True) for k in ('numerator','denominator')]
        ln,ld=[specialize(orig[k],False) for k in ('numerator','denominator')]
        pole={(2,0,1):1,(0,0,0):-1};v4={(4,0,0):1}
        assert not add(mul(mul(nx,ld),mul(pole,pole)),mul(mul(ln,dx),v4)),row
        nm,nd=stats(term['numerator'],True);dm,dd=stats(term['denominator'],True)
        lm,lnd=stats(orig['numerator'],False);ldm,ldd=stats(orig['denominator'],False)
        bound=max(max(nd[j]+ldd[j]+(4 if j==0 else 2 if j==2 else 0),lnd[j]+dd[j]+(4 if j==0 else 0)) for j in range(3))+1
        height=nm*ldm*4+lm*dm;base=1<<max(1,height.bit_length())
        name=f'R{row}'
        lines += [f'namespace {name}',
            f'def nx : Expr 3 := substitute sigmaX (originalNumerator {row} 1 18)',
            f'def dx : Expr 3 := substitute sigmaX (originalDenominator {row} 1 18)',
            f'def ln : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalNumeratorCircuits {row})',
            f'def ld : Expr 3 := substitute sigmaOne (Born23LowerCancellation811.originalDenominatorCircuits {row})',
            'def crossCircuit : Expr 3 := .add (.mul (.mul nx ld) (.pow pole 2))',
            '    (.mul (.mul ln dx) (.pow (.var 0) 4))',
            'theorem cross_zero (v N X : K) : eval ![v,N,X] crossCircuit=0 := by',
            f'  exact check_sound _ {bound} {base} [{base}] 0 (by decide) ![v,N,X]',
            'theorem cross_binding (v N X : K) :',
            f'    eval ![v,N,X,1] (originalNumerator {row} 1 18) *',
            f'      Born23LowerCancellation811.literalDenominator v N {row} * (v^2*X-1)^2 =',
            f'    (-Born23LowerCancellation811.literalNumerator v N {row}) *',
            f'      eval ![v,N,X,1] (originalDenominator {row} 1 18) * v^4 := by',
            '  apply sub_eq_zero.mp', '  have hc := cross_zero v N X',
            '  simpa only [crossCircuit,eval,nx,dx,ln,ld,pole,eval_at_x,eval_at_one,',
            '    Born23LowerCancellation811.literalNumerator,Born23LowerCancellation811.literalDenominator,',
            '    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,',
            '    Int.cast_neg,Int.cast_one,neg_mul,sub_eq_add_neg,neg_neg] using hc',
            'theorem fraction_binding (v N X : K) (h : Regular v N X) (h1 : Regular v N 1) :',
            f'    originalTerm v N X {row} 1 18 * (v^2*X-1)^2 =',
            f'      -Born23LowerCancellation811.squareCoefficient v N {row} * v^4 := by',
            f'  have hd := Born23ScalarGuards811.N{index}.original_denominators_ne v N X h 18',
            f'  change eval ![v,N,X,1] (originalDenominator {row} 1 18) ≠ 0 at hd',
            f'  have hld := Born23LowerCancellation811.literal_denominators_ne v N h1 {row}',
            '  have hc := weighted_fraction hd hld (cross_binding v N X)',
            '  simpa only [originalTerm,neg_div,Born23LowerCancellation811.literal_square_coefficient v N h1] using hc',
            '#print axioms cross_binding','#print axioms fraction_binding',f'end {name}','']
        audits.append({'source_index':index,'lower_record_index':lower['records'][row]['original_record_index'],'degree_guard':bound,'base':base})
    lines += ['end','end JonesRec.Holonomic.Born23CoefficientSquare811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    print(json.dumps({'module':str(OUTPUT),'checks':audits,'kernel_build_passed':False,'ann_all_proved':False}))


if __name__=='__main__':main()
