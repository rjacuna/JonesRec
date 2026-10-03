#!/usr/bin/env python3
"""Decode the terminal 71 original Lean fractions without the renderer.

Literal and pointer provenance only. This does not assert source vanishing
or replace the separate kernel proofs and actual finite-source instantiation.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import decode, mul

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT/'out/holonomic_source/parallel_811/actual_integrated_terminal_two_first_cleared_recipe_char0.json'
SOURCE_SHA = '0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'
DEFINITIONS = ROOT/'lean/JonesRec/Holonomic/TerminalFirstRecipes811.lean'


def original(terms):
    result={}
    for powers,n,d in terms:
        if len(powers)!=3:
            raise ValueError('Original variable dimension differs')
        key=tuple(powers)
        result[key]=result.get(key,Fraction())+Fraction(int(n),int(d))
    return {key:value for key,value in result.items() if value}


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SOURCE_SHA:
        raise ValueError('Immutable first-terminal source changed')
    data=json.loads(raw)
    for source in data['sources']:
        if hashlib.sha256(Path(source['path']).read_bytes()).hexdigest()!=source['sha256']:
            raise ValueError('Original first-terminal producer source changed')
    text=DEFINITIONS.read_text()
    literals=dict(re.findall(r'^def (original(?:Numerator|Denominator)\d+) : Expr 3 := (.+)$',text,re.M))
    if len(literals)!=142:
        raise ValueError('Original literal inventory differs')
    components=mutations=products=pointers=zeros=0
    atoms={}
    for entry in data['literal_fraction_catalog']:
        for f in entry['exact_denominator_factor_recipe']['factors']:
            key=json.dumps(f['polynomial'])
            if key not in atoms:
                atoms[key]=len(atoms)
    atom_lits=dict(re.findall(r'^def (factorCircuit\d+) : Expr 3 := (.+)$',text,re.M))
    if len(atom_lits)!=20:
        raise ValueError('Factor atom inventory differs')
    atom_polys=[]
    for key,i in atoms.items():
        found=decode(atom_lits[f'factorCircuit{i}'],3)
        if found!=original(json.loads(key)):
            raise ValueError('Original denominator atom changed')
        atom_polys.append(found)
    for entry in data['literal_fraction_catalog']:
        i=entry['id']
        for part in ('Numerator','Denominator'):
            found=decode(literals[f'original{part}{i}'],3)
            expected=original(entry[part.lower()])
            if found!=expected:
                raise ValueError('Original signed polynomial component changed')
            components+=1
            changed=found.copy()
            changed[(0,0,0)]=changed.get((0,0,0),Fraction())+1
            if changed==expected:
                raise ValueError('Polynomial mutation was not rejected')
            mutations+=1
        product=re.search(r'^def denominatorProduct'+str(i)+r' \(v N X : K\) : K := (.+)$',text,re.M)[1]
        match=re.fullmatch(r'\((-?\d+) : K\)((?:\*\(factorValue v N X \d+\)\^\d+)*)',product)
        if not match:
            raise ValueError('Unrecognized denominator product circuit')
        unit=Fraction(int(match[1]))
        expanded={(0,0,0):unit} if unit else {}
        for fid,power in re.findall(r'factorValue v N X (\d+)\)\^(\d+)',match[2]):
            for _ in range(int(power)):
                expanded=mul(expanded,atom_polys[int(fid)])
        if expanded!=original(entry['denominator']):
            raise ValueError('Original signed denominator product differs')
        products+=1

    def matrix(name,record):
        nonlocal pointers,zeros
        rows,columns=record['rows'],record['columns']
        source={(e['row'],e['column']):e['fraction_id'] for e in record['entries']}
        for row in range(rows):
            literal=re.search(r'^def '+name+'Ids'+str(row)+r' : Fin '+str(columns)+r' → Option \(Fin 71\) := !\[([^\]]+)\]$',text,re.M)[1]
            values=literal.split(',')
            if len(values)!=columns:
                raise ValueError('Sparse row dimensions differ')
            for column,value in enumerate(values):
                expected=source.get((row,column))
                if value!=('none' if expected is None else f'some {expected}'):
                    raise ValueError('Original sparse coordinate pointer changed')
                pointers+=1
                zeros+=int(expected is None)
        selector=re.search(r'def '+name+r'Ids \(r : Fin \d+\)[^\n]*\n([^\n]+)',text)[1]
        expected='!['+','.join(f'{name}Ids{r}' for r in range(rows))+']r'
        if re.sub(r'\s+','',selector)!=expected:
            raise ValueError('Original sparse row selector changed')
    for key,name in [('original_strict_weighted_pair4x4','originalWeightedPair4'),
                     ('canceled_unweighted_pair4x4','unweightedPair4'),
                     ('actual_negative_terminal_embedding4x2','negativeEmbedding4'),
                     ('original_Hgen4x16','originalHgen4x16'),('scalar_constraints2x8','scalarConstraint2x8')]:
        matrix(name,data[key])
    for key,name in [('physical_flux4','physicalFlux4'),('original_shifted_flux4','shiftedFlux4'),
                     ('canceled_divided_shifted_flux4','dividedFlux4'),
                     ('actual_effective_first_constraint_integrand2','effectiveIntegrand2')]:
        columns=2 if name=='effectiveIntegrand2' else 4
        matrix(name,dict(rows=2,columns=columns,entries=[dict(row=r['scalar_constraint_row'],**e)
                    for r in data['scalar_first_primitive_rows'] for e in r[key]]))
    report=dict(schema='terminal.first.original71.readback.v1',source_sha256=SOURCE_SHA,
                definitions_sha256=hashlib.sha256(DEFINITIONS.read_bytes()).hexdigest(),
                literal_components_checked=components,denominator_atoms_checked=20,
                signed_denominator_products_checked=products,original_sparse_pointers_checked=pointers,
                original_zero_coordinates_checked=zeros,polynomial_component_mutations_rejected=mutations,
                original_source_artifacts_checked=len(data['sources']),literal_provenance_checked=True,
                kernel_coefficient_bindings_complete=False,ann_all_proved=False)
    target=SOURCE.parent/'terminal_first_original71_readback.json'
    target.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':
    main()
