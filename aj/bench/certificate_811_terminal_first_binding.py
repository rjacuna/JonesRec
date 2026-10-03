#!/usr/bin/env python3
"""Retain all 71 terminal first-axis fractions and exact sparse pointers.

This renderer preserves expanded signed numerator/denominator literals. It
does not evaluate a weighted transport at its pole or assert annihilation.
Independent readback and Lean coefficient/source proofs are separate steps.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from certificate_lean_original_readback import mul

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT/'out/holonomic_source/parallel_811/actual_integrated_terminal_two_first_cleared_recipe_char0.json'
SOURCE_SHA = '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'
NS = 'JonesRec.Holonomic.TerminalFirstRecipes811'
TARGET = ROOT/'lean/JonesRec/Holonomic/TerminalFirstRecipes811.lean'


def balanced(items, operation, zero):
    if not items:
        return zero
    if len(items) == 1:
        return items[0]
    half = len(items)//2
    return operation(balanced(items[:half],operation,zero),balanced(items[half:],operation,zero))


def polynomial(terms):
    result = {}
    for powers,n,d in terms:
        if len(powers)!=3 or any(int(x)<0 for x in powers):
            raise ValueError('Bad retained three-variable exponent')
        key=tuple(map(int,powers))
        result[key]=result.get(key,Fraction())+Fraction(int(n),int(d))
    return {key:value for key,value in result.items() if value}


def circuit(terms):
    items=[]
    for powers,n,d in terms:
        if int(d)!=1:
            raise ValueError('Noninteger raw polynomial coefficient')
        factors=[f'(.int ({n}))']+[f'(.pow (.var {i}) {p})' for i,p in enumerate(powers) if p]
        items.append(balanced(factors,lambda a,b:f'(.mul {a} {b})','(.int 1)'))
    return balanced(items,lambda a,b:f'(.add {a} {b})','(.int 0)')


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SOURCE_SHA:
        raise ValueError('Immutable endpoint-safe primitive recipe changed')
    data=json.loads(raw)
    if data['variables']!=['v','N','X1'] or len(data['literal_fraction_catalog'])!=71:
        raise ValueError('Original terminal literal inventory changed')
    factors=[]
    factor_ids={}
    for entry in data['literal_fraction_catalog']:
        for f in entry['exact_denominator_factor_recipe']['factors']:
            key=json.dumps(f['polynomial'])
            if key not in factor_ids:
                factor_ids[key]=len(factors)
                factors.append(f['polynomial'])
    if len(factors)!=20 or polynomial(factors[14])!={(0,0,1):Fraction(1),(0,2,0):Fraction(-1)}:
        raise ValueError('Raw weighted-only denominator position changed')
    lines=['import JonesRec.Recon.PolynomialCircuit','',
           '/-! Original 71 terminal-first fractions, with their signed raw polynomial',
           'literals and exact sparse coordinates. Weighted M4 is retained solely as',
           'strict-interior provenance. Endpoint proofs use canceled U4 and divided c.',
           f'Source SHA256: {hashlib.sha256(raw).hexdigest()}. No Ann premise. -/',
           f'namespace {NS}','open Recon.PolynomialCircuit','open scoped Matrix BigOperators',
           'noncomputable section','variable {K : Type*} [Field K]',
           'set_option maxRecDepth 100000']
    for i,terms in enumerate(factors):
        lines.append(f'def factorCircuit{i} : Expr 3 := {circuit(terms)}')
    lines += ['def factorCircuit (i : Fin 20) : Expr 3 :=',
              '  !['+','.join(f'factorCircuit{i}' for i in range(20))+'] i',
              'def factorValue (v N X : K) (i : Fin 20) : K := eval ![v,N,X] (factorCircuit i)',
              '/-- All endpoint-safe coefficient atoms are nonzero. The raw weighted',
              'connection alone has atom14 = X-N^2, which is deliberately excluded. -/',
              'structure Regular (v N X : K) : Prop where',
              '  nonzero : ∀ i : Fin 20, i ≠ 14 → factorValue v N X i ≠ 0']
    for i,entry in enumerate(data['literal_fraction_catalog']):
        if entry['id']!=i:
            raise ValueError('Unordered retained fraction ids')
        for name in ('numerator','denominator'):
            lines.append(f'def original{name.title()}{i} : Expr 3 := {circuit(entry[name])}')
            recipe=entry[f'exact_{name}_factor_recipe']
            unit=Fraction(int(recipe['unit_numerator']),int(recipe['unit_denominator']))
            if unit.denominator!=1:
                raise ValueError('Noninteger polynomial factor unit')
            rebuilt={(0,0,0):unit} if unit else {}
            for f in recipe['factors']:
                for _ in range(f['multiplicity']):
                    rebuilt=mul(rebuilt,polynomial(f['polynomial']))
            if rebuilt!=polynomial(entry[name]):
                raise ValueError('Signed raw polynomial factorization changed')
        recipe=entry['exact_denominator_factor_recipe']
        expr=f'({recipe["unit_numerator"]} : K)'
        for f in recipe['factors']:
            fid=factor_ids[json.dumps(f['polynomial'])]
            expr+=f'*(factorValue v N X {fid})^{f["multiplicity"]}'
        lines.append(f'def denominatorProduct{i} (v N X : K) : K := {expr}')
    for name in ('Numerator','Denominator'):
        lines += [f'def original{name} (i : Fin 71) : Expr 3 :=',
                  '  !['+','.join(f'original{name}{i}' for i in range(71))+'] i']
    lines += ['def originalValue (v N X : K) (i : Fin 71) : K :=',
              '  eval ![v,N,X] (originalNumerator i)/eval ![v,N,X] (originalDenominator i)',
              'def valueOpt (v N X : K) : Option (Fin 71) → K',
              '  | none => 0','  | some i => originalValue v N X i']

    def matrix(name,record,constant=False):
        nonlocal lines
        rows,columns=record['rows'],record['columns']
        ids=[[None]*columns for _ in range(rows)]
        for entry in record['entries']:
            r,c,i=entry['row'],entry['column'],entry['fraction_id']
            if not 0<=r<rows or not 0<=c<columns or not 0<=i<71 or ids[r][c] is not None:
                raise ValueError('Invalid sparse original pointer')
            ids[r][c]=i
            if constant and any(p[2] for part in ('numerator','denominator') for p,_,_ in data['literal_fraction_catalog'][i][part]):
                raise ValueError('Constant tensor row retains index dependence')
        for r,row in enumerate(ids):
            vals=','.join('none' if i is None else f'some {i}' for i in row)
            lines.append(f'def {name}Ids{r} : Fin {columns} → Option (Fin 71) := ![{vals}]')
        lines += [f'def {name}Ids (r : Fin {rows}) : Fin {columns} → Option (Fin 71) :=',
                  '  !['+','.join(f'{name}Ids{r}' for r in range(rows))+'] r']
        args='v N' if constant else 'v N X'
        point='v N 1' if constant else 'v N X'
        lines += [f'def {name} ({args} : K) : Matrix (Fin {rows}) (Fin {columns}) K :=',
                  f'  fun r c => valueOpt {point} ({name}Ids r c)']

    for key,name,constant in [
        ('original_strict_weighted_pair4x4','originalWeightedPair4',False),
        ('canceled_unweighted_pair4x4','unweightedPair4',False),
        ('actual_negative_terminal_embedding4x2','negativeEmbedding4',False),
        ('original_Hgen4x16','originalHgen4x16',True),
        ('scalar_constraints2x8','scalarConstraint2x8',True)]:
        matrix(name,data[key],constant)
    for key,name in [('physical_flux4','physicalFlux4'),('original_shifted_flux4','shiftedFlux4'),
                     ('canceled_divided_shifted_flux4','dividedFlux4'),
                     ('actual_effective_first_constraint_integrand2','effectiveIntegrand2')]:
        columns=2 if name=='effectiveIntegrand2' else 4
        record=dict(rows=2,columns=columns,entries=[dict(row=r['scalar_constraint_row'],**e)
                    for r in data['scalar_first_primitive_rows'] for e in r[key]])
        matrix(name,record)
    lines += ['def preproductD (v N X : K) : K := originalValue v N X 45',
              'end',f'end {NS}']
    text='\n'.join(lines)+'\n'
    if not TARGET.exists() or TARGET.read_text()!=text:
        TARGET.write_text(text)
    print(json.dumps(dict(path=str(TARGET),sha256=hashlib.sha256(TARGET.read_bytes()).hexdigest(),
                          source_sha256=hashlib.sha256(raw).hexdigest(),bytes=TARGET.stat().st_size,
                          fractions=71,factor_atoms=20,ann_all_proved=False)))


if __name__=='__main__':
    main()
