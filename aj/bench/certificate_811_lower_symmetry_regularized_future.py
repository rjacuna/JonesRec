"""True future quotient coefficients, with the nonzero edge gauge retained."""
import hashlib
import json
from pathlib import Path

from certificate_811_terminal_recovery_common_readback import parse,times
from certificate_811_lower_symmetry_future_recipe import at_future,terms

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PIN='4cdc0ce4f5a9f350f65a5e8ab71d3369c6447266eda7c2ca3ba6b029e551b421'
GAUGE={(1,2):1,(3,2):-1}


def main():
    path=OUT/'actual_lower_symmetry_primitive_future_factor_recipe.json';raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:raise ValueError('pinned future factor recipe differs')
    recipe=json.loads(raw);source_path=Path(recipe['original_source']['path']);source_raw=source_path.read_bytes()
    if hashlib.sha256(source_raw).hexdigest()!=recipe['original_source']['sha256']:
        raise ValueError('original26 primitive coefficient provenance differs')
    source=json.loads(source_raw);values={};denominators={}
    for f in recipe['original_fraction_future_factor_records']:
        num=at_future(parse(f['integral_future_factor_quotient_numerator3'],3))
        den=at_future(parse(f['original_denominator3'],3))
        if not den:raise ValueError('regularized future coefficient denominator vanishes')
        scaled=times(GAUGE,num)
        values[f['original_fraction_id']]=dict(original_fraction_id=f['original_fraction_id'],
            original_denominator_recipe_id=f['original_denominator_recipe_id'],
            quotient_at_future_fraction2=dict(numerator=terms(num),denominator=terms(den)),
            actual_edge_gauge_times_quotient_fraction2=dict(numerator=terms(scaled),denominator=terms(den)),
            coefficient_future_zero_is_not_used=True)
    for entry in recipe['original_denominator_recipes']:
        record=entry['original_signed_factor_recipe'];rebuilt={(0,0):int(record['unit'][0])}
        if record['unit'][1]!='1':raise ValueError('unexpected nonintegral original denominator unit')
        factors=[]
        for f in record['factors']:
            p=at_future(parse(f['polynomial'],3))
            if not p:raise ValueError('original future denominator atom is zero')
            factors.append(dict(polynomial2=terms(p),multiplicity=f['multiplicity']))
            for _ in range(f['multiplicity']):rebuilt=times(rebuilt,p)
        if rebuilt!=at_future(parse(record['polynomial'],3)):
            raise ValueError('future denominator signed-factor product differs')
        denominators[entry['original_recipe_id']]=dict(unit=record['unit'],factors=factors,polynomial2=terms(rebuilt))
    rows=[]
    for row in source['recipes']:
        if not row['original_second_primitive44']:continue
        entries=[]
        for column,fid in row['original_second_primitive44']:
            f=values[fid]
            if f['quotient_at_future_fraction2']['numerator']:
                entries.append(dict(original_source44_column=column,original_primitive_fraction_id=fid))
        rows.append(dict(original_row=row['row'],nonzero_regularized_future_entries=entries,
            literal_original_upper12_coefficients=row['original_terminal12_upper'],
            literal_original_full16_upper_coefficients=row['canonical_full16_upper'],
            literal_original_Hgen4_multiplier=row['exact_terminal_Hgen4_multiplier'],
            actual_future_source_contraction_proof_complete=False))
    result=dict(schema='actual.lower.symmetry.regularized.future.coefficient.recipe.v1',variables=['v','N'],
        source=dict(path=str(path),sha256=PIN,bytes=len(raw)),original_symmetry_source=recipe['original_source'],
        future_square='Y=v^2*N^2',original_future_quotient_fractions2=list(values.values()),
        exact_future_denominator_factor_recipes2=denominators,remaining26_rows=rows,
        regularized_future_edge_gauge2=terms(GAUGE),
        regularized_future_edge_gauge='-(v-v^(-1))*v^(2*n+2)=(1-v^2)*v*N^2',
        interior_edge_identity='(v^(2*k)-v^2*N^2)*edgeWeight(n,k)=-(v-v^(-1))*v^(n+k+1)*futureEdgeWeight(n,k), for k<=n',
        future_edge_weight='(-1)^k*qfac(n+1-k)/(qfac(k)^2*qfac(n+k+1))',
        original_Nat_subtraction_edgeWeight_at_n_plus1_not_zero=True,
        minimal_empty_full16_rows=[8,9,20,21],minimal_future_nonzero_source44_columns=[12,13,32,33],
        gauge_not_discarded_or_declared_zero=True,actual_channel_future_vanishing_and_top_matching_separately_required=True,
        out_of_box_source_not_evaluated=True,source_zero_premise=False,
        exact_integer_quotient_and_denominator_replays_complete=True,ann_all_proved=False)
    destination=OUT/'actual_lower_symmetry_primitive_regularized_future_readout.json'
    if destination.exists():
        if json.loads(destination.read_text())!=result:raise ValueError('preserve completed actual future readout coefficients')
    else:destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                          bytes=destination.stat().st_size,rows=len(rows))),flush=True)


if __name__=='__main__':main()
