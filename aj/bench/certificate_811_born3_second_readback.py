#!/usr/bin/env python3
"""Independently read the original born3 K2 matrix literals and pointers.

Also compare every coordinate with the original eleven-state matrix feeding
the born3 55-moment recipe. This establishes literal provenance only.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import decode

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE_PIN = "0245915ef425b6e13762a2ee9f0e4b8bc2bea3495f01d03ea052f450eb514f19"
MOMENT_PIN = "03564a1730675c26aec216eb710458bb78ec880d5e2cab0044305f34ff2651e3"


def original_polynomial(rows, variables):
    result = {}
    for powers,numerator,denominator in rows:
        if len(powers) != variables or (variables==4 and powers[3] != 0):
            raise ValueError("Unexpected endpoint dependence in original born3 matrix")
        key = tuple(powers[:3])
        result[key] = result.get(key,Fraction())+Fraction(int(numerator),int(denominator))
    return {key:value for key,value in result.items() if value}


def require_literal_pair(numerator, denominator, original, variables):
    if numerator != original_polynomial(original["numerator"],variables):
        raise ValueError("Original born3 numerator changed")
    if denominator != original_polynomial(original["denominator"],variables):
        raise ValueError("Original born3 denominator changed")


def main():
    source_path = OUT/"actual_integrated_born3_second_source_recipe.json"
    moment_path = OUT/"actual_integrated_born3_color55_char0_recipe.json"
    raw,moment_raw = source_path.read_bytes(),moment_path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SOURCE_PIN or hashlib.sha256(moment_raw).hexdigest()!=MOMENT_PIN:
        raise ValueError("Original born3 source or moment ledger changed")
    original,moments = json.loads(raw),json.loads(moment_raw)
    source_artifacts = original["sources"]
    for source in source_artifacts:
        if hashlib.sha256(Path(source["path"]).read_bytes()).hexdigest()!=source["sha256"]:
            raise ValueError("Original born3 source artifact changed")
    if original["variables"] != ["v","N","X2","X3"] or moments["variables"] != ["v","N","Y"]:
        raise ValueError("Original born3 variable order changed")
    if original["original_born3_affine16_to_invariant11"] != [0,1,2,4,5,6,7,8,10,11,15]:
        raise ValueError("Original born3 affine selector changed")
    if original["original_endpoint_source44_tail3_rows"] != [4*i+3 for i in range(11)]:
        raise ValueError("Original endpoint tail-three selector changed")
    definitions_path = ROOT/"lean/JonesRec/Holonomic/Born3SecondBinding811/Definitions.lean"
    text = definitions_path.read_text()
    literals = dict(re.findall(r"^def (original(?:Numerator|Denominator)\d+) : Expr 3 := ([^\n]+)$",text,re.M))
    if len(literals)!=42:
        raise ValueError("Incomplete original polynomial inventory")
    pairs = [(decode(literals[f"originalNumerator{i}"],3),decode(literals[f"originalDenominator{i}"],3))
             for i in range(21)]
    if pairs[0]!=({}, {(0,0,0):Fraction(1)}):
        raise ValueError("Original zero coordinate is not literal zero")
    ids = {int(name):[int(value) for value in values.split(",")]
           for name,values in re.findall(r"^def rowIds(\d+) : Fin 11 → Fin 21 := !\[([^\]]+)\]$",text,re.M)}
    if set(ids)!=set(range(11)) or any(len(row)!=11 for row in ids.values()):
        raise ValueError("Incomplete original sparse coordinate map")
    selector = re.search(r"def originalRowIds[^\n]+\n([^\n]+)",text)[1]
    expected = "!["+",".join(f"rowIds{i}" for i in range(11))+"]r"
    if re.sub(r"\s+","",selector)!=expected:
        raise ValueError("Original row selector changed")
    units = {int(name):[int(value) for value in values.split(",")]
             for name,values in re.findall(r"^def momentUnitRow(\d+) : Fin 11 → ℤ := !\[([^\]]+)\]$",text,re.M)}
    if set(units)!=set(range(11)) or any(len(row)!=11 or any(unit not in (1,-1) for unit in row)
                                           for row in units.values()):
        raise ValueError("Original moment signed-unit inventory changed")
    unit_selector = re.search(r"def momentUnit \([^\n]+\n([^\n]+)",text)[1]
    expected_unit = "(!["+",".join(f"momentUnitRow{i}" for i in range(11))+"]r)c"
    if re.sub(r"\s+","",unit_selector)!=expected_unit:
        raise ValueError("Original moment signed-unit selector changed")
    for component in ('Numerator','Denominator'):
        expr = re.search(r"def originalMoment"+component+r"[^\n]+\n([^\n]+)",text)[1]
        expected_expr = ".mul(.int(momentUnitrc))(original"+component+"(originalRowIdsrc))"
        if re.sub(r"\s+","",expr)!=expected_expr:
            raise ValueError("Original moment signed literal expression changed")
    sparse = {(entry["row"],entry["column"]):entry["original_fraction"]
              for entry in original["original_born3_strict_k2_connection11_sparse"]}
    moment_sparse = {(entry["row"],entry["column"]):entry
                     for entry in moments["source"]["original_remaining_index11_sparse"]}
    if len(sparse)!=33 or len(moment_sparse)!=33 or set(sparse)!=set(moment_sparse):
        raise ValueError("Original born3 or moment sparse domain changed")
    zero4 = {"numerator":[],"denominator":[[[0,0,0,0],"1","1"]]}
    zero3 = {"numerator":[],"denominator":[[[0,0,0],"1","1"]]}
    pointers = components = moment_components = mutations = zero_coordinates = negative_units = 0
    used = set()
    for r in range(11):
        leaf = ROOT/f"lean/JonesRec/Holonomic/Born3SecondBinding811/R{r}.lean"
        changes = re.findall(r"change originalValue v N Y (\d+)=compactK11 v N Y (\d+) (\d+)",leaf.read_text())
        if len(changes)!=11:
            raise ValueError("Original row proof pointer inventory changed")
        for c,index in enumerate(ids[r]):
            if not 0<=index<21 or changes[c]!=(str(index),str(r),str(c)):
                raise ValueError("Original row proof pointer changed")
            numerator,denominator = pairs[index]
            source_pair = sparse.get((r,c),zero4)
            require_literal_pair(numerator,denominator,source_pair,4)
            unit = units[r][c]
            require_literal_pair({key:unit*value for key,value in numerator.items()},
                                 {key:unit*value for key,value in denominator.items()},
                                 moment_sparse.get((r,c),zero3),3)
            negative_units += int(unit==-1)
            pointers += 1
            components += 2
            moment_components += 2
            used.add(index)
            if (r,c) in sparse:
                for changed_component in range(2):
                    changed = (numerator,denominator)[changed_component].copy()
                    changed[(0,0,0)] = changed.get((0,0,0),Fraction())+1
                    try:
                        require_literal_pair(changed if changed_component==0 else numerator,
                                             denominator if changed_component==0 else changed,source_pair,4)
                    except ValueError:
                        mutations += 1
                    else:
                        raise ValueError("Altered original coefficient escaped readback")
            else:
                zero_coordinates += 1
    if pointers!=121 or mutations!=66 or zero_coordinates!=88 or negative_units!=13 or used!=set(range(21)):
        raise ValueError("Incomplete original born3 readback")
    report = {"schema":"born3_second_original_independent_readback_v1","source_sha256":SOURCE_PIN,
              "born3_color55_source_sha256":MOMENT_PIN,
              "definitions_sha256":hashlib.sha256(definitions_path.read_bytes()).hexdigest(),
              "original_source_artifact_pins_checked":len(source_artifacts),
              "original_sparse_coordinate_pointers_checked":pointers,
              "original_fraction_components_checked":components,
              "born3_color55_original_fraction_components_checked":moment_components,
              "born3_color55_original_negative_units_checked":negative_units,
              "literal_zero_coordinates_checked":zero_coordinates,"unique_nonzero_fraction_pairs_checked":20,
              "numerator_and_denominator_mutations_rejected":mutations,
              "all_original_literals_and_selectors_match":True,
              "actual_source_kernel_binding_complete":False,"ann_all_proved":False}
    target = OUT/"born3_second_original_readback.json"
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(report,indent=2)+"\n")
    temporary.replace(target)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
