"""Export a small portable reduction DAG as kernel arithmetic obligations.

The output certificate proves its cleared polynomial numerator vanishes and
its rational expression is zero on its original regular domain. It does not
identify any leaf with a source matrix or prove a sequence relation.
"""
import argparse
import hashlib
import json
from pathlib import Path

from check_physical_reduction_dag import replay


def polynomial(terms):
    result = '(.int 0)'
    for exponent, coefficient in terms:
        term = f'(.int ({coefficient}))'
        for i, power in enumerate(exponent):
            if power:
                term = f'(.mul {term} (.pow (.var {i}) {power}))'
        result = f'(.add {result} {term})'
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    if args.destination.exists():
        raise FileExistsError('preserve existing source')
    blob = args.artifact.read_bytes()
    data = json.loads(blob)
    report = data['report']
    coordinate = report['coordinate']
    if (report['physical_offset'] != 1 or type(coordinate) is not int or
            not 0 <= coordinate < 174):
        raise ValueError('this exporter handles saved offset1 coordinates0..173')
    schema = report['schema']
    if schema == '811.actual.physical.step.reduction.dag.v1':
        component = ''
    elif schema == '811.actual.physical.born.reduction.dag.v1':
        kind = report['kind']
        if kind not in {'interior', 'lower', 'upper'}:
            raise ValueError('unknown born component')
        component = 'Born' + kind.capitalize()
    else:
        raise ValueError('unknown physical reduction schema')
    checked = replay(data)
    # Uniform separating degree and carry-free base, independently checked by
    # PolynomialCircuit.check. A singleton modulus needs no primality premise.
    length = max(checked['structural_numerator_degree_bound']) + 1
    base = 2 ** checked['structural_numerator_mass_bits']
    namespace = f'JonesRec.Holonomic.PhysicalReductionOffset1{component}Coordinate{coordinate}'
    lines = ['import JonesRec.Recon.RationalCircuit',
             f'-- Portable proposal SHA256 {hashlib.sha256(blob).hexdigest()}',
             f'namespace {namespace}', 'set_option maxHeartbeats 0',
             'set_option maxRecDepth 100000']
    for i, node in enumerate(data['nodes']):
        if node['op'] == 'rational_leaf':
            expression = f'(.mul {polynomial(node["numerator"])} (.inv {polynomial(node["denominator"])}))'
        else:
            expression = f'(.{node["op"]} node{node["left"]} node{node["right"]})'
        lines.append(f'def node{i} : Recon.RationalCircuit.Expr 3 := {expression}')
    lines += [f'def output : Recon.RationalCircuit.Expr 3 := node{data["output"]}',
              'def numerator : Recon.PolynomialCircuit.Expr 3 := (Recon.RationalCircuit.fraction output).1',
              'theorem cleared_numerator_zero {R : Type*} [CommRing R] (xs : Fin 3 → R) :',
              '    Recon.PolynomialCircuit.eval xs numerator = 0 := by',
              f'  exact Recon.PolynomialCircuit.check_sound numerator {length} {base} [{base}] 0 (by decide +kernel) xs',
              '/-- Arithmetic only: original leaf guards and actual-source bindings remain separate. -/',
              'theorem rational_output_zero {K : Type*} [Field K] (xs : Fin 3 → K)',
              '    (h : Recon.RationalCircuit.Regular xs output) :',
              '    Recon.RationalCircuit.eval xs output = 0 := by',
              '  have hs := (Recon.RationalCircuit.fraction_sound xs output h).1',
              '  change Recon.RationalCircuit.eval xs output =',
              '    Recon.PolynomialCircuit.eval xs numerator / _ at hs',
              '  rw [cleared_numerator_zero, zero_div] at hs',
              '  exact hs', '#print axioms cleared_numerator_zero',
              '#print axioms rational_output_zero', f'end {namespace}', '']
    args.destination.write_text('\n'.join(lines))


if __name__ == '__main__':
    main()
