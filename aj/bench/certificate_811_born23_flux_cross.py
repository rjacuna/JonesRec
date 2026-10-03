#!/usr/bin/env python3
"""Packed bridge to uncancelled flux/matrix product fractions."""
import json
from pathlib import Path
from certificate_811_born23_flux_terms import make_specs
from certificate_lean_original_readback import decode,add,mul

ROOT=Path(__file__).resolve().parents[2]
OUTPUT=ROOT/'lean/JonesRec/Holonomic/Born23FluxCross811.lean'


def main():
    definitions,cases,raw=make_specs()
    lines=['import JonesRec.Holonomic.Born23FluxTerms811',
           'namespace JonesRec.Holonomic.Born23FluxCross811',
           'open Recon.PolynomialCircuit Born23FluxFactors811 Born23FluxTerms811 Born23CoefficientRecipes811',
           'noncomputable section','variable {K : Type*} [Field K]',
           'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
           'set_option exponentiation.threshold 100000000']
    checks=[]
    for (index,row,col,term,cn,cd),(rn,rd) in zip(cases,raw):
        assert not add(mul(decode(cn[0],3,definitions),decode(rd[0],3,definitions)),
                       {k:-c for k,c in mul(decode(rn[0],3,definitions),decode(cd[0],3,definitions)).items()})
        limit=max(max(cn[2][j]+rd[2][j],rn[2][j]+cd[2][j]) for j in range(3))+1
        mass=cn[1]*rd[1]+rn[1]*cd[1];base=1<<max(1,mass.bit_length())
        name=f'R{row}C{col}T{term}';compact='Born23FluxTerms811.'+name
        lines += [f'namespace {name}',f'def numerator : Expr 3 := {rn[0]}',f'def denominator : Expr 3 := {rd[0]}',
             f'def crossCircuit : Expr 3 := .add (.mul {compact}.numerator denominator)',
             f'    (.mul (.int (-1)) (.mul numerator {compact}.denominator))',
             'theorem cross_binding (v N X : K) :',
             f'    eval ![v,N,X] {compact}.numerator * eval ![v,N,X] denominator =',
             f'    eval ![v,N,X] numerator * eval ![v,N,X] {compact}.denominator := by',
             '  apply sub_eq_zero.mp',
             f'  have hc := check_sound crossCircuit {limit} {base} [{base}] 0 (by decide) ![v,N,X]',
             '  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc',
             'theorem denominator_ne (v N X : K) (h : Regular v N X)',
             '    (hlower : v^2*N^2-X ≠ 0) : eval ![v,N,X] denominator ≠ 0 := by',
             '  have hy : X-v^2*N^2 ≠ 0 := by',
             '    intro he','    apply hlower','    linear_combination -he',
             '  have hm : v^4*(N^2*X)-1 ≠ 0 := by',
             '    convert h.mixed using 1 <;> ring',
             '  simp only [denominator,S,T,C,J,R,Y,H,eval,Matrix.cons_val_zero,Matrix.cons_val_one,',
             '    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,',
             '    Int.cast_neg,Int.cast_one,mul_one,neg_one_mul,← sub_eq_add_neg]',
             '  apply_rules [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.color2,h.odd,h.color3,h.self,hy,hm,mul_ne_zero,pow_ne_zero]',
             'theorem fraction_binding (v N X : K) (h : Regular v N X)',
             '    (hlower : v^2*N^2-X ≠ 0) :',
             f'    originalTerm v N X {row} {col} {term}=eval ![v,N,X] numerator / eval ![v,N,X] denominator := by',
             f'  rw [{compact}.fraction_binding v N X h]',
             f'  exact (div_eq_div_iff ({compact}.denominator_ne v N X h)',
             '    (denominator_ne v N X h hlower)).2 (cross_binding v N X)',
             '#print axioms cross_binding','#print axioms denominator_ne','#print axioms fraction_binding',f'end {name}']
        checks.append({'source_index':index,'term_index':term,'degree_guard':limit,'base':base})
    lines+=['end','end JonesRec.Holonomic.Born23FluxCross811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    print(json.dumps({'module':str(OUTPUT),'checks':checks,'kernel_build_passed':False,'ann_all_proved':False}))


if __name__=='__main__':main()
