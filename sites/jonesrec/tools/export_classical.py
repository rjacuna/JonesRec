"""Export classical A-polynomials and exact specializations of the displayed operators."""
import gzip
import json
from collections import defaultdict
from pathlib import Path
import subprocess
import tempfile
from sage.all import PolynomialRing, ZZ
from export_objects import OUT, asset, read_database
from aj.pretty import eps, to_Q


def coefficients(terms):
    return [[int(degree), int(exponent), str(value)]
            for (degree, exponent), value in sorted(terms.items()) if value]


def factor_list(terms, ring, executable):
    result = subprocess.run([executable], input=str(ring(terms)).replace(' ', ''),
                            text=True, capture_output=True, check=True)
    scalar, *factors = result.stdout.splitlines()
    content = ring(scalar)
    content_factors = []
    entries = []
    for factor in factors:
        power, expression = factor.split('\t', 1)
        polynomial = ring(expression)
        degree = int(polynomial.degree(ring.gen(0)))
        entry = {'degree': degree, 'power': int(power), 'terms': coefficients(polynomial.dict())[::-1]}
        if degree == 0:
            content *= polynomial ** entry['power']
            entry['degree'] = int(polynomial.degree(ring.gen(1)))
            content_factors.append(entry)
        else:
            entries.append(entry)
    entries.sort(key=lambda entry: entry['degree'])
    content_factors.sort(key=lambda entry: entry['degree'])
    return content, entries, {'scalar': scalar, 'factors': content_factors}


def polynomial_record(kind, polynomial, executable):
    if not polynomial:
        return {kind: [], kind+'Factors': None}
    ring = polynomial.parent()
    content, factors, content_factors = factor_list(polynomial.dict(), ring, executable)
    return {kind: coefficients(polynomial.dict()),
            kind+'Factors': {'content': coefficients(content.dict())[::-1], 'factors': factors,
                             'contentFactors': content_factors}}


def write_classical(records):
    """Write independently loadable classical records and their availability index."""
    for knot, record in records.items():
        asset('classical', knot, record)
    asset('classical', 'index', sorted(records))


def export(executable):
    catalog = json.loads((OUT / 'manifest.json').read_text())
    # X is the shift variable, Y the multiplication variable.
    ring = PolynomialRing(ZZ, names=('X', 'Y'))
    X, Y = ring.gens()
    data = defaultdict(dict)
    data['0_1'].update(polynomial_record('A',X - 1,executable))
    data['0_1'].update(polynomial_record('epsA',X - 1,executable))
    inputs = Path(__file__).with_name('object_inputs') / 'culler_apolys.json.gz'
    with gzip.open(inputs, 'rt', encoding='utf-8') as stream:
        reduced_polynomials = json.load(stream)
    variables = str.maketrans('LM', 'XY')
    for knot, expression in reduced_polynomials.items():
        reduced = ring(expression.translate(variables))
        if knot == '8_5':
            # AJ, “Guessing Ahat”: the trefoil-group quotient supplies LM^12 - 1
            # in Culler's longitude convention.
            reduced *= X * Y**12 - 1
        data[knot].update(polynomial_record('A', (X - 1) * reduced, executable))
    with read_database('jonesrec_ops.sqlite') as db:
        for knot, entry in catalog['knots'].items():
            for kind, stored_kind in (('A', 'A'), ('H', 'C')):
                operator = entry['operators'].get(kind)
                if not operator:
                    continue
                row = db.execute("SELECT coeffs FROM ops WHERE id=? AND knot=? AND kind=?",
                                 (operator['revision'], knot, stored_kind)).fetchone()
                terms = {(b,j,e): c for b,j,e,c in json.loads(row[0])}
                specialization = ring({(b, 2*j): c for (b,j), c in eps(to_Q(terms, stored_kind)).items()})
                data[knot].update(polynomial_record('eps'+kind,specialization,executable))
    write_classical(data)


def main():
    flags = subprocess.check_output(['pkg-config','--cflags','--libs','flint'], text=True).split()
    with tempfile.TemporaryDirectory() as directory:
        executable = Path(directory) / 'classical-factor'
        source = Path(__file__).with_name('classical_factor.c')
        subprocess.run(['cc','-O2',source,'-o',executable,*flags], check=True)
        export(executable)


if __name__ == '__main__':
    main()
