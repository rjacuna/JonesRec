"""Empirical growth envelopes, trained on smaller knots and tested on held-outs.

These concern stored reconstructed operators, not certified source recurrences.
They must never be substituted into the all-index cutoff as proved bounds.
Run with Sage's Python because presentation metadata uses the existing engine.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from ahat_budget import operator_metrics, normalize_q_height
from pretty import load

ROOT = Path(__file__).resolve().parents[1]
# Fixed powers selected before inspecting held-out knots, not fitted exponents.
POWERS = {'E_order': 1, 'Q_degree': 2, 'A_height': 3}


def fit_envelopes(rows):
    if not rows:
        raise ValueError('empty training set')
    result = {}
    for metric, power in POWERS.items():
        ratios = [(Fraction(row['candidate'][metric], row['word_length']**power),
                   row['knot']) for row in rows]
        ratio, witness = max(ratios)
        result[metric] = dict(power=power, numerator=ratio.numerator,
                              denominator=ratio.denominator, witness=witness,
                              formula=f'ceil({ratio} * word_length^{power})')
    return result


def predict(envelopes, word_length):
    if word_length <= 0:
        raise ValueError('positive word length required')
    result = {}
    for metric, env in envelopes.items():
        num = env['numerator'] * word_length**env['power']
        result[metric] = (num + env['denominator'] - 1)//env['denominator']
    return result


def collect(knot, kind):
    from qholo import load_J, knot_word
    import modjones
    op, _ = load(knot, kind)
    shift, normalized = normalize_q_height(op)
    J, meta = load_J(knot)
    word, strands, route, extra = knot_word(knot, meta)
    row = dict(knot=knot, kind=kind, word=word, word_length=len(word),
               table_crossings=int(knot.split('_')[0]), strands=strands,
               route=route, honest_J_values=len(J),
               q_scalar_exponent=-shift, candidate=operator_metrics(normalized),
               status='reconstructed_operator_metrics_not_source_budget')
    if route in ('plat', 'plat2b'):
        b = strands//2
        standard = [[2*i+1, 2*i+2] for i in range(b)]
        bottom, top = extra.get('bottom', standard), extra.get('top', standard)
        w = int(modjones.plat_writhe_general(word, bottom, top, strands))
        sa = int(modjones.plat_sA(word, bottom, top, strands))
        sb = int(modjones.plat_sB(word, bottom, top, strands))
        r = 4*b+1+4*len(word)
        row['source'] = dict(bridges=b, internal_coordinates=r,
                             internal_residue_classes=4**r, writhe=w, sA=sa, sB=sb,
                             support_center_coefficients=[0, sa-sb-2*w, -w],
                             support_halfwidth_coefficients=[0, sa+sb-2, len(word)])
        # Values are Laurent polynomials in q=A^-4, indexed by color N=n+1.
        # This tests the source support envelope without recurrence extension.
        checks = []
        mirror_checks = []
        for n, value in enumerate(J):
            exps = [int(e) for e, c in value.items() if c]
            if not exps:
                continue
            lo, hi = -4*max(exps), -4*min(exps)
            center = n*(sa-sb)-w*(n*n+2*n)
            radius = len(word)*n*n+n*(sa+sb-2)
            checks.append(dict(n=n, lower_slack=lo-(center-radius),
                               upper_slack=center+radius-hi))
            mirror_checks.append(dict(n=n, lower_slack=lo-(-center-radius),
                                      upper_slack=-center+radius-hi))
        row['source']['honest_support_check'] = dict(
            checked_values=len(checks),
            violations=[x for x in checks if min(x['lower_slack'], x['upper_slack']) < 0],
            lower_edge_hits=sum(x['lower_slack'] == 0 for x in checks),
            upper_edge_hits=sum(x['upper_slack'] == 0 for x in checks),
            reflected_center_fits_all_values=all(
                min(x['lower_slack'], x['upper_slack']) >= 0 for x in mirror_checks),
            presentation_matches_observed_support=all(
                min(x['lower_slack'], x['upper_slack']) >= 0 for x in checks))
    return row


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--train-max-crossings', type=int, default=7)
    parser.add_argument('--holdout-crossings', type=int, default=8)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args(argv)
    if args.train_max_crossings >= args.holdout_crossings:
        parser.error('held-out crossing number must exceed training maximum')
    reports, errors = {}, []
    for kind, suffix in [('A', 'ahat'), ('C', 'recC')]:
        paths = sorted((ROOT/'out/qholo').glob(f'*_{suffix}.json'),
                       key=lambda p: tuple(map(int, p.name.split('_')[:2])))
        rows = []
        for path in paths:
            knot = path.name.rsplit('_', 1)[0]
            c = int(knot.split('_')[0])
            if c > args.train_max_crossings and c != args.holdout_crossings:
                continue
            try:
                row = collect(knot, kind)
            except (FileNotFoundError, LookupError, KeyError) as exc:
                errors.append(dict(knot=knot, kind=kind, error=str(exc)))
                continue
            rows.append(row)
            print(f'{kind} {knot}: length={row["word_length"]} '
                  f'order={row["candidate"]["E_order"]} '
                  f'Qdegree={row["candidate"]["Q_degree"]} '
                  f'height={row["candidate"]["A_height"]}', flush=True)
        train = [r for r in rows if r['table_crossings'] <= args.train_max_crossings]
        envelopes = fit_envelopes(train)
        for row in rows:
            row['split'] = ('train' if row['table_crossings'] <= args.train_max_crossings
                            else 'holdout')
            row['prediction'] = predict(envelopes, row['word_length'])
            row['violations'] = {m: dict(predicted=row['prediction'][m],
                                         actual=row['candidate'][m])
                                 for m in POWERS if row['candidate'][m] > row['prediction'][m]}
        assert all(not r['violations'] for r in rows if r['split'] == 'train')
        recalibrated = fit_envelopes(rows)
        integer_envelopes = {m: dict(power=e['power'],
            coefficient=(e['numerator']+e['denominator']-1)//e['denominator'],
            witness=e['witness'], status='covers_observed_candidates_only; includes_holdout_data')
            for m, e in recalibrated.items()}
        reports[kind] = dict(envelopes=envelopes, rows=rows,
                             recalibrated_integer_envelopes=integer_envelopes,
                             held_out_violations=[r['knot'] for r in rows
                                                  if r['split'] == 'holdout' and r['violations']])
    result = dict(training_max_crossings=args.train_max_crossings,
                  holdout_crossings=args.holdout_crossings, reports=reports, errors=errors,
                  numerical_source_budget=None, numerical_cutoff=None,
                  interpretation='Empirical search-sizing hypotheses only. '
                  'A failed held-out envelope is falsified for stored candidates; '
                  'a successful envelope is not a proved source budget.')
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2)+'\n')
    print('Held-out violations:', {k: v['held_out_violations'] for k, v in reports.items()})
    return result


if __name__ == '__main__':
    main()
