"""Literal gauge-unit provenance for the born23 color multiplier.

Pure Python exact sparse-polynomial replay; no Sage job or source sampling.
The physical outside-source ratio excludes the unborn first edge weight.
The immutable 104-law incident matrix uses fr rather than the full v*fr
edge-weight color ratio, so its outside multiplier retains that unit v.
"""
import hashlib, json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'


def polynomial(records):
    return {tuple(e): Fraction(int(a), int(b)) for e, a, b in records if Fraction(int(a), int(b))}


def times(a, b):
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = tuple(x+y for x,y in zip(ea, eb))
            out[e] = out.get(e, 0)+ca*cb
    return {e:c for e,c in out.items() if c}


def rational(record):
    return polynomial(record['numerator']), polynomial(record['denominator'])


def product(a, b): return times(a[0], b[0]), times(a[1], b[1])


def encoded(a):
    def pol(p): return [[list(e), str(c.numerator), str(c.denominator)] for e,c in sorted(p.items())]
    return dict(numerator=pol(a[0]), denominator=pol(a[1]))


def equal(a, b): return times(a[0], b[1]) == times(b[0], a[1])


def main():
    original_path = OUT / 'actual_integrated_born23_local_provenance.json'
    original = json.loads(original_path.read_text())
    components = original['outsideColorFactorComponents']
    actual_ratio = ({(0,0,0,0):Fraction(1)}, {(0,0,0,0):Fraction(1)})
    for name in ['scaleColor','Ucolor','Ucolor','forcedPositiveMiddleColor','forcedNegativeLeafColor']:
        actual_ratio = product(actual_ratio, rational(components[name]))
    gauge_unit = ({(1,0,0,0):Fraction(1)}, {(0,0,0,0):Fraction(1)})
    if not equal(product(gauge_unit, actual_ratio), rational(original['outsideColorFactor'])):
        raise ArithmeticError('literal outside factor is not v times physical outside ratio')
    # [n+1-k]/[n+k+2] equals v*(v²N²-X)/(v⁴N²X-1).
    # Keep a formal V=v^k to avoid a square-root assumption on X.
    qi_numerator = {(2,2,0):Fraction(1), (0,0,2):Fraction(-1)}
    qi_denominator = {(4,2,2):Fraction(1), (0,0,0):Fraction(-1)}
    fr = (qi_numerator, qi_denominator)
    full_edge_ratio = (times({(1,0,0):Fraction(1)}, qi_numerator), qi_denominator)
    # Evaluate the original qinteger numerator and denominator independently
    # as Laurent polynomials before clearing their common v-v^-1 factor.
    actual_qinteger_ratio = ({(1,1,-1):Fraction(1), (-1,-1,1):Fraction(-1)},
                            {(2,1,1):Fraction(1), (-2,-1,-1):Fraction(-1)})
    if not equal(full_edge_ratio, actual_qinteger_ratio):
        raise ArithmeticError('incident edge-weight gauge unit replay failed')
    result = dict(schema='actual.integrated.born23.color.factor.provenance.v1',
                  original_local_provenance=dict(path=str(original_path),
                     sha256=hashlib.sha256(original_path.read_bytes()).hexdigest()),
                  scalar_variables=original['scalar_variables'],
                  physicalOutsideColorRatio=encoded(actual_ratio),
                  incidentEdgeWeightGaugeUnit=encoded(gauge_unit),
                  local104OutsideColorFactor=original['outsideColorFactor'],
                  exact_sparse_polynomial_crossproduct=True,
                  edgeWeightColorRatio=dict(variables=['v','N','V1'],
                      ratio=encoded(full_edge_ratio), local104IncidentGauge=encoded(fr),
                      original_qinteger_Laurent_ratio=encoded(actual_qinteger_ratio),
                      original_qinteger_common_guard='v-v^-1 != 0',
                      original_qinteger_ratio='qn(n+1-k1)/qn(n+k1+2)',
                      exact_identity='edgeWeightColorRatio = v * local104IncidentGauge',
                      domain='n,k1 natural; k1<=n; all original qinteger/field guards retained'),
                  factor_recipe='local104OutsideColorFactor = incidentEdgeWeightGaugeUnit * physicalOutsideColorRatio',
                  physicalOutsideColorRatio_definition='born23Outside(v,n+1)/born23Outside(v,n)',
                  provenance='immutable local 104-law color incident contains fr; the full unborn first edge-weight ratio is v*fr',
                  actual_source_ratio_kernel_binding_complete=False,
                  immutable_local104_inputs_changed=False, ann_all_proved=False)
    path = OUT / 'actual_integrated_born23_color_factor_provenance.json'
    path.write_text(json.dumps(result, separators=(',', ':'))+'\n')
    print(json.dumps(dict(path=str(path), bytes=path.stat().st_size,
                          sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          exact_sparse_polynomial_crossproduct=True)))


if __name__ == '__main__': main()
