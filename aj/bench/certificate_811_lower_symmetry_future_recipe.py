"""Exact primitive future-factor audit, retaining the actual boundary debt.

Vanishing of a rational coefficient at Y=v²N² does not authorize evaluating
it against an out-of-box source.  This export provides only the literal
factorization for a future endpoint regularization proof.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from certificate_811_terminal_recovery_common_readback import parse,plus,times
from certificate_811_terminal_first_difference4_readback import quotient

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
FUTURE_FACTOR={(0,0,1):1,(2,2,0):-1}


def terms(p):
    if any(Fraction(c).denominator!=1 for c in p.values()):
        raise ValueError('future-factor quotient is not integral')
    return [[list(e),str(int(c)),'1'] for e,c in sorted(p.items())]


def at_future(p):
    out={}
    for (a,b,y),c in p.items():out=plus(out,{(a+2*y,b+2*y):c})
    return out


def main():
    path=OUT/'actual_integrated_lower_symmetry_char0_recipe.json'
    raw=path.read_bytes();source=json.loads(raw)
    if source['variables']!=['v','N','Y'] or source['report']['source_rows']!=40:
        raise ValueError('original symmetry family variable/source ordering differs')
    family=[r for r in source['recipes'] if r['original_second_primitive44']]
    if len(family)!=26:raise ValueError('original nonzero primitive family differs')
    fraction_ids=sorted({i for r in family for _,i in r['original_second_primitive44']})
    unique_denominators=sorted({source['literal_fraction_catalog'][i]['denominator_recipe_id'] for i in fraction_ids})
    fractions=[]
    for index in fraction_ids:
        f=source['literal_fraction_catalog'][index];num,den=parse(f['numerator'],3),parse(f['denominator'],3)
        q=quotient({e:Fraction(c) for e,c in num.items()},{e:Fraction(c) for e,c in FUTURE_FACTOR.items()})
        if times(q,FUTURE_FACTOR)!=num or at_future(num):
            raise ValueError('exact original primitive numerator future-factor replay differs')
        if not at_future(den):raise ValueError('original primitive denominator has a future pole')
        fractions.append(dict(original_fraction_id=index,original_denominator_recipe_id=f['denominator_recipe_id'],
            original_numerator3=f['numerator'],original_denominator3=f['denominator'],
            integral_future_factor_quotient_numerator3=terms(q),
            exact_original_numerator_equals_future_factor_times_quotient=True,
            original_denominator_at_future2=terms(at_future(den))))
    denominators=[];atoms=set()
    for index in unique_denominators:
        recipe=source['denominator_factor_recipes'][index]
        replay={(0,0,0):Fraction(*map(int,recipe['unit']))}
        for item in recipe['factors']:
            f=parse(item['polynomial'],3)
            if any(e[2] for e in f):
                if f!={(0,0,1):1} or item['multiplicity']!=1:
                    raise ValueError('nontrivial primitive Y denominator pole differs')
            atoms.add(json.dumps(item['polynomial'],sort_keys=True))
            for _ in range(item['multiplicity']):replay=times(replay,f)
        if replay!=parse(recipe['polynomial'],3):
            raise ValueError('original primitive denominator signed factor replay differs')
        denominators.append(dict(original_recipe_id=index,original_signed_factor_recipe=recipe))
    nonzero_upper=[r['row'] for r in family if r['original_terminal12_upper']]
    result=dict(schema='actual.lower.symmetry.primitive.future.factor.recipe.v1',variables=['v','N','Y'],
        original_source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),
        original_nonzero_primitive_rows=[r['row'] for r in family],original_nonzero_primitive_count=26,
        exact_future_factor3=terms(FUTURE_FACTOR),unique_primitive_fractions=len(fractions),
        exact_integer_numerator_product_replays=len(fractions),original_fraction_future_factor_records=fractions,
        unique_original_denominator_recipes=len(denominators),original_denominator_recipes=denominators,
        only_Y_dependent_denominator_atom='Y with multiplicity1',
        other_denominator_atoms=['v','N','v*N-1','v*N+1','v^2*N-1','v^2*N+1','v^3*N^2-1','v^3*N^2+1'],
        all38_original_denominators_regular_at_future=True,
        original_guard_scope='QGeneric v, N=v^n, Y=v^(2*k2), all natural n,k2; Y nonzero',
        original_terminal12_nonzero_upper_rows=nonzero_upper,
        original_full16_upper_and_exact_Hgen4_corrections_retained_by_source_reference=True,
        actual_out_of_box_source_not_evaluated=True,
        regularized_actual_future_source_boundary_binding_complete=False,
        future_kernel_obligation='Regularize the actual weighted primitive before evaluating its true top; retain original top channel/born terms and match canonical contracted full16/Et upper face. Coefficient future zero alone is insufficient.',
        characteristic_zero_integer_coefficients=True,all_index_source_telescope_proved=False,
        raw_target_modified=False,independent_source_zero_premise=False,ann_all_proved=False)
    destination=OUT/'actual_lower_symmetry_primitive_future_factor_recipe.json'
    if destination.exists():
        if json.loads(destination.read_text())!=result:
            raise ValueError('preserve completed primitive future-factor artifact')
    else:destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
        bytes=destination.stat().st_size,fraction_product_replays=len(fractions),denominator_replays=len(denominators),
        nonzero_original_upper12_rows=nonzero_upper)),flush=True)


if __name__=='__main__':main()
