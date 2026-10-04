"""Bounded physical readouts over QQ(v,N), retaining all source recipes.

Run --initialize once through memory_guard; then one --step per guarded job.
Every row is compared with the independently saved v=4 symbolic-N row.
This produces coefficient identities, not an all-index annihilation proof.
"""
import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj'), str(ROOT / 'aj/bench')]
from sage.all import QQ, PolynomialRing, load, vector
from certificate_811_integrated_augmented_pullback import OriginalData, ActualFiber, BornFiber
from certificate_811_integrated_augmented_source_relations import origin
from literal_serialization_equal import atomic_literal_save
from streaming_sage_pickle import load
from monic_fraction_units import normalize_fraction_units
from certificate_811_target_source_sparse_solve import validate_origins

OUT = ROOT / 'out/holonomic_source/parallel_811'
CACHE = OUT / 'actual_raw9_parameter_fiber_char0_v_N.sobj'


def row_path(step):
    return OUT / ('actual_raw9_physical_pullback_char0_offset' + str(step) + '.sobj')


def sharded_row_path(step):
    return OUT / ('actual_raw9_physical_pullback_char0_offset' + str(step) + '_sharded')


def preserve(path):
    if path.exists() or path.with_suffix('.json').exists():
        raise ValueError('preserve completed or orphan artifact: ' + str(path))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument('--initialize', action='store_true')
    group.add_argument('--step', type=int)
    ap.add_argument('--flat-gcd', action='store_true', help='use exact flattened coefficient gcd arithmetic')
    ap.add_argument('--flat-matrix-action', action='store_true', help='multiply rational rows in a flat three-variable field')
    ap.add_argument('--bulk-lowering', action='store_true', help='construct flat-to-nested coefficients in bulk')
    ap.add_argument('--tensor174-action', action='store_true',
        help='use audited87-core source and color actions; keep full action fallback')
    ap.add_argument('--source-only-tensor', action='store_true',
        help='retain the previous source-only tensor dispatch for explicit comparison')
    ap.add_argument('--color174-action', action='store_true',
        help='dispatch exact original color174 through the separately audited87-core color action')
    ap.add_argument('--check-color174-binding', action='store_true',
        help='check configured source and color bindings and exit without producing a physical row')
    ap.add_argument('--check-tensor174-binding', action='store_true',
        help='check the configured source tensor binding and exit before producing a physical row')
    ap.add_argument('--normalized-born-solve', action='store_true',
        help='solve required born infinity rows with normalized exact elimination')
    ap.add_argument('--sparse-parameter-shift', action='store_true',
        help='transport N-shift exponents directly instead of polynomial substitution')
    checkpoint_group = ap.add_mutually_exclusive_group()
    checkpoint_group.add_argument('--save-born-stage', action='store_true',
        help='save exact third-source state before entering born reduction')
    checkpoint_group.add_argument('--resume-born-stage', type=Path,
        help='resume a hash-bound saved third-source state')
    ap.add_argument('--sharded-born-stage', action='store_true',
        help='save and verify checkpoint coordinates with separate bounded pickle memos')
    ap.add_argument('--sharded-output', action='store_true',
        help='save outgoing row and all original vector recipes in separate checked shards')
    ap.add_argument('--save-transport-stages', action='store_true',
        help='checkpoint exact color action and third-source reduction separately')
    ap.add_argument('--resume-transport-stage', type=Path,
        help='resume one hash-bound completed color/reduction stage')
    args = ap.parse_args()
    # The original color matrix has the separately checked shared leaf
    # [[R,R],[0,1]]. Factoring it after the two87-core products avoids doing
    # identical leaf arithmetic in every174-matrix entry. Binding still
    # checks every original block before this exact action is used.
    if (args.tensor174_action and args.step is not None
            and not args.source_only_tensor and not args.check_tensor174_binding):
        args.color174_action = True
    if args.source_only_tensor and not args.tensor174_action:
        ap.error('--source-only-tensor requires --tensor174-action')
    if args.source_only_tensor and args.color174_action:
        ap.error('--source-only-tensor conflicts with --color174-action')
    if args.bulk_lowering and not args.flat_matrix_action:
        ap.error('--bulk-lowering requires --flat-matrix-action')
    if args.tensor174_action and not (args.flat_matrix_action and args.bulk_lowering):
        ap.error('--tensor174-action requires --flat-matrix-action and --bulk-lowering')
    if args.color174_action and not args.tensor174_action:
        ap.error('--color174-action requires --tensor174-action, --flat-matrix-action and --bulk-lowering')
    if args.initialize and (args.check_tensor174_binding or args.check_color174_binding):
        ap.error('readonly binding checks require --step, not --initialize')
    if args.check_color174_binding and not args.color174_action:
        ap.error('--check-color174-binding requires --color174-action')
    if args.check_tensor174_binding and not args.tensor174_action:
        ap.error('--check-tensor174-binding requires --tensor174-action')
    if args.sharded_born_stage and not args.save_born_stage:
        ap.error('--sharded-born-stage requires --save-born-stage')
    if args.resume_transport_stage and args.resume_born_stage:
        ap.error('resume only one completed stage')
    if args.initialize and (args.save_transport_stages or args.resume_transport_stage):
        ap.error('transport checkpoints require a physical step')
    started = time.perf_counter()
    if args.initialize:
        preserve(CACHE)
        data = OriginalData()
        P = PolynomialRing(QQ, ['v', 'N'])
        F = P.fraction_field()
        v, N = map(F, P.gens())
        print(json.dumps(dict(stage='original_inputs_loaded', seconds=time.perf_counter()-started)), flush=True)
        fiber = ActualFiber(data, 2, coefficient_field=F, parameter_v=v, parameter_N=N)
        report = dict(status='exact_char0_physical_fiber', coefficient_field='QQ(v,N)',
            inputs=[origin(path) for path in data.paths], ann_all_proved=False,
            seconds=time.perf_counter()-started)
        atomic_literal_save(CACHE, dict(fiber_fields={k: value for k, value in fiber.__dict__.items()
            if k not in ['data', 'born']}, born_fields={k: value for k, value in fiber.born.__dict__.items()
            if k != 'o'}, report=report))
        report['artifact'] = origin(CACHE)
        CACHE.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps(report), flush=True)
        return
    if not 1 <= args.step <= 22:
        raise ValueError('physical offset must be 1..22')
    destination = sharded_row_path(args.step) if args.sharded_output else row_path(args.step)
    if not (args.check_tensor174_binding or args.check_color174_binding):
        preserve(destination)
    cached = load(str(CACHE))
    validate_origins(cached['report'], origin)
    fiber = ActualFiber.__new__(ActualFiber)
    fiber.__dict__.update(cached['fiber_fields'])
    fiber.born = BornFiber.__new__(BornFiber)
    fiber.born.__dict__.update(cached['born_fields'])
    fiber.born.o = fiber
    def trace(stage, **fields):
        print(json.dumps(dict(stage=stage, seconds=time.perf_counter()-started,
            **fields)), flush=True)
    fiber.stage_trace = trace
    if args.normalized_born_solve:
        from normalized_rational_solve import right_solve
        fiber.born_infinity_solver = right_solve
    F, v, N = fiber.F, fiber.v, fiber.N
    if args.flat_gcd:
        from flat_coefficient_gcd import install_flat_gcd
        install_flat_gcd(F)
    if args.flat_matrix_action:
        from flat_rational_matrix_action import FlatRowAction
        from normalized_rational_solve import NormalizedRowAction
        action = FlatRowAction
        if args.bulk_lowering:
            from bulk_flat_rational_matrix_action import BulkFlatRowAction
            action = BulkFlatRowAction
        fiber.row_multipliers = {fiber.K: action(fiber.K, trace=True),
            fiber.born.K: action(fiber.born.K, trace=True),
            F: NormalizedRowAction(F)}
        if args.tensor174_action:
            from tensor174_rational_matrix_action import Tensor174RowAction
            if args.color174_action:
                from source_color174_rational_matrix_action import SourceColor174RowAction
                tensor_action = SourceColor174RowAction(fiber.K, fiber.M, fiber.C, trace=True)
                tensor_action.bind_color()
                trace('color174_source_binding_complete', **tensor_action.color_action.binding)
            else:
                tensor_action = Tensor174RowAction(fiber.K, fiber.M, trace=True)
            tensor_action.bind_source()
            fiber.row_multipliers[fiber.K] = tensor_action
            trace('tensor174_source_binding_complete', **tensor_action.binding)
            if args.check_tensor174_binding or args.check_color174_binding:
                print(json.dumps(dict(status=('configured_actual_source_color174_binding_checked' if args.color174_action
                    else 'configured_actual_tensor174_source_binding_checked'),
                    cache_input=origin(CACHE), binding=tensor_action.binding,
                    color_binding=(tensor_action.color_action.binding if args.color174_action else None),
                    born_backend=type(fiber.row_multipliers[fiber.born.K]).__name__,
                    scalar_backend=type(fiber.row_multipliers[F]).__name__,
                    production_row_created=False, ann_all_proved=False)), flush=True)
                return
    inputs = [origin(CACHE)]
    if args.step == 1:
        seed = vector(F, 1319)
        seed[0] = 1
    else:
        previous_path = row_path(args.step-1)
        if not previous_path.exists() and sharded_row_path(args.step-1).is_dir():
            previous_path = sharded_row_path(args.step-1)
            from sharded_born_checkpoint import load_output
            previous = load_output(previous_path, row_only=True)
            previous_origin = origin(previous_path / 'manifest.json')
        else:
            previous = load(str(previous_path))
            previous_origin = origin(previous_path)
        validate_origins(previous['report'], origin)
        inputs.append(previous_origin)
        if args.sparse_parameter_shift:
            from monomial_parameter_shift import ParameterShift
            shift = ParameterShift(F)
        else:
            def shift(f):
                return F(f.numerator()(v, v*N))/f.denominator()(v, v*N)
        seed = previous['row'].apply_map(shift).change_ring(F)
        del previous  # The previous source recipes are not needed by this step.
    physical_inputs = list(inputs)
    if args.save_transport_stages:
        from sharded_born_checkpoint import save_state
        def transport_checkpoint(role):
            def checkpoint(state):
                path = OUT / ('actual_raw9_physical_pullback_char0_offset' +
                    str(args.step) + '_' + role + '_sharded')
                preserve(path)
                trace(role + '_save_begin')
                report = dict(physical_offset=args.step, inputs=list(inputs),
                    physical_inputs=physical_inputs, stage_role=role,
                    ann_all_proved=False, status='exact_transport_stage')
                save_state(path, state, report)
                report['artifact'] = origin(path / 'manifest.json')
                path.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
                trace(role + '_save_complete', path=str(path))
            return checkpoint
        fiber.color_action_checkpoint = transport_checkpoint('color_stage')
        fiber.third_reduction_checkpoint = transport_checkpoint('third_stage')
    if args.resume_born_stage:
        if args.resume_born_stage.is_dir():
            from sharded_born_checkpoint import load_state
            stage = load_state(args.resume_born_stage)
            stage_origin = origin(args.resume_born_stage / 'manifest.json')
        else:
            stage = load(str(args.resume_born_stage))
            stage_origin = origin(args.resume_born_stage)
        validate_origins(stage['report'], origin)
        if stage['report']['physical_offset'] != args.step:
            raise ValueError('saved born stage belongs to a different physical offset')
        if stage['report'].get('physical_inputs', stage['report']['inputs']) != physical_inputs:
            raise ValueError('saved born stage has different original input artifacts')
        if stage['state']['incoming'] != seed:
            raise ArithmeticError('saved born stage differs from the exact shifted prior row')
        inputs.append(stage_origin)
        row, recipe = fiber.finish_pullback(**stage['state'])
    else:
        if args.save_born_stage:
            stage_path = OUT / ('actual_raw9_physical_pullback_char0_offset' +
                str(args.step) + ('_born_stage_sharded' if args.sharded_born_stage
                                 else '_born_stage.sobj'))
            preserve(stage_path)
            def checkpoint(state):
                trace('born_stage_save_begin')
                stage_report = dict(physical_offset=args.step, inputs=list(inputs),
                    physical_inputs=physical_inputs,
                    ann_all_proved=False, status='exact_third_source_state_before_born')
                if args.sharded_born_stage:
                    from sharded_born_checkpoint import save_state
                    save_state(stage_path, state, stage_report)
                    stage_report['artifact'] = origin(stage_path / 'manifest.json')
                else:
                    atomic_literal_save(stage_path, dict(state=state, report=stage_report))
                    stage_report['artifact'] = origin(stage_path)
                stage_path.with_suffix('.json').write_text(json.dumps(stage_report, indent=2)+'\n')
                trace('born_stage_save_complete', path=str(stage_path))
            fiber.pullback_checkpoint = checkpoint
        if args.resume_transport_stage:
            from sharded_born_checkpoint import load_state
            stage = load_state(args.resume_transport_stage)
            validate_origins(stage['report'], origin)
            report = stage['report']
            if report['physical_offset'] != args.step or report['physical_inputs'] != physical_inputs:
                raise ValueError('transport stage has different physical inputs')
            role = report['stage_role']
            expected = {'incoming': 1319, 'weighted': 174, 'literal': 174}
            if role == 'third_stage':
                expected.update(coeff=1068, flux=174, lower=174, upper=174)
            elif role != 'color_stage':
                raise ValueError('unknown transport stage role')
            if set(stage['state']) != set(expected) or any(
                    len(stage['state'][name]) != size for name, size in expected.items()):
                raise ValueError('transport stage vector bindings differ')
            if stage['state']['incoming'] != seed:
                raise ArithmeticError('transport stage differs from exact shifted prior row')
            inputs.append(origin(args.resume_transport_stage / 'manifest.json'))
            if role == 'color_stage':
                row, recipe = fiber.pullback_from_color(**stage['state'])
            else:
                row, recipe = fiber.pullback_from_reduced(**stage['state'])
        else:
            row, recipe = fiber.pullback(seed)
    row = row.apply_map(normalize_fraction_units)
    modular_path = OUT / ('actual_raw9_physical_pullback_symbolic_N_v4' +
        ('' if args.step == 1 else '_offset'+str(args.step)) + '.sobj')
    modular = load(str(modular_path))
    G = modular['row'].base_ring()
    def specialize(f):
        den = f.denominator().change_ring(G)(G(4), G.gen())
        if not den:
            raise ArithmeticError('v=4 specialization has an identically zero denominator')
        return G(f.numerator().change_ring(G)(G(4), G.gen()))/den
    if row.apply_map(specialize).change_ring(G) != modular['row']:
        raise ArithmeticError('char0 physical row fails symbolic-N readback')
    report = dict(status='exact_char0_physical_pullback', coefficient_field='QQ(v,N)',
        physical_offset=args.step, nonzero=sum(bool(f) for f in row),
        original_flux_recipes_retained=True, symbolic_N_readback_coordinates=1319,
        serialization_replay='literal_numerators_denominators',
        coefficient_gcd_backend='flat' if args.flat_gcd else 'default',
        matrix_action_backend=('tensor174_source_color_with_bulk_fallback' if args.color174_action else
            'tensor174_source_with_bulk_fallback' if args.tensor174_action
            else 'flat' if args.flat_matrix_action else 'default'),
        tensor174_source_binding=(tensor_action.binding if args.tensor174_action else None),
        color174_source_binding=(tensor_action.color_action.binding if args.color174_action else None),
        bulk_coefficient_lowering=args.bulk_lowering,
        born_infinity_solver='normalized_required_row' if args.normalized_born_solve else 'full_inverse',
        parameter_shift_backend='sparse_monomial' if args.sparse_parameter_shift else 'polynomial_substitution',
        scalar_unit_backend='monic_denominator' if args.flat_matrix_action else 'default',
        flat_row_restoration='consuming_private_products' if args.flat_matrix_action else 'default',
        transport_checkpoint_backend='sharded_color_and_third' if args.save_transport_stages else 'none',
        resumed_transport_stage=(str(args.resume_transport_stage) if args.resume_transport_stage else None),
        ann_all_proved=False, inputs=inputs+[origin(modular_path)],
        seconds=time.perf_counter()-started)
    if args.sharded_output:
        from sharded_born_checkpoint import save_output
        save_output(destination, dict(row=row, recipe=recipe, report=report))
        report['artifact'] = origin(destination / 'manifest.json')
    else:
        atomic_literal_save(destination, dict(row=row, recipe=recipe, report=report))
        report['artifact'] = origin(destination)
    destination.with_suffix('.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
