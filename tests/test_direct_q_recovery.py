"""Exact direct-Q recovery, independent stored inputs, and public dispatch."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from sage.all import diagonal_matrix, matrix
from jonesrec import Knot, Operator
from jonesrec._algebra import rings
from jonesrec._backend import root
from jonesrec._cache import operator_binding
from jonesrec._receipts import DEFAULTS
from jonesrec._worker import setup

setup()
from q_peripheral import forward_action, cyclic_relation, _trace, source_rings, substitute_uv, calibrate
from quantum_longitude import FM, tm, M


def receipt(knot):
    return json.loads((root()/DEFAULTS[knot]).read_text())


def embed(coefficient):
    def part(poly):
        return sum((FM(c)*tm**(-4*int(i))*M**(2*int(j))
                    for (i,j),c in poly.dict().items()),FM.zero())
    return part(coefficient.numerator())/part(coefficient.denominator())


class DirectQRecoveryTests(unittest.TestCase):
    def test_unknot_reduced_forward_shift(self):
        action=forward_action({'U':[['-t^2-t^-2']],'V':[['-t^-3*x']]})
        self.assertEqual(action,matrix(rings()[0],[[1]]))
        self.assertEqual(cyclic_relation(action)[0],[-1,1])

    def test_four_knots_exact_matrix_and_operator_identities(self):
        for knot,order in [('3_1',2),('4_1',3),('5_1',2),('5_2',4)]:
            with self.subTest(knot=knot):
                saved=receipt(knot)
                action=forward_action(saved['matrix_source'],mirror=saved['design']['calibration']['mirror'])
                old=matrix(FM,saved['forward_action'])
                basis=diagonal_matrix(FM,[tm**(2*j) for j in range(action.nrows())])
                self.assertEqual(action.apply_map(embed),basis.inverse()*old*basis)
                coefficients,_=cyclic_relation(action)
                self.assertEqual(len(coefficients)-1,order)
                expected=list(map(FM,saved['operator_coefficients']))
                self.assertEqual(list(map(embed,coefficients)),[c/expected[-1] for c in expected])
                # Independent stored operator uses q^(n-1); the public API
                # performs that index conversion explicitly in from_record.
                expected_operator=Operator.from_record(saved['design']['stored_A'])
                self.assertEqual(Operator(coefficients).op(),expected_operator.op().monic())

    def test_parity_and_parameter_characters_are_checked(self):
        with self.assertRaisesRegex(ValueError,'even and V odd'):
            _trace('1+x',odd=False)
        with self.assertRaisesRegex(ValueError,'even and V odd'):
            _trace('x',odd=False)
        with self.assertRaisesRegex(ValueError,'framing character'):
            forward_action({'U':[['t']],'V':[['0']]})
        # A cancelled odd denominator is supported exactly.
        field=source_rings()[1]
        Q=field.gen(1)
        self.assertEqual(_trace('1/x',odd=True),Q/(1+Q)**2)

    def test_separate_substitution_and_independent_calibration(self):
        for knot in ('3_1','4_1','5_1','5_2'):
            saved=receipt(knot); design=saved['design']
            honest=dict(design['calibration']['honest_J2'])
            mirror,calibration=calibrate(saved['matrix_source']['U'],honest,design['geometry'])
            self.assertEqual(mirror,design['calibration']['mirror'])
            self.assertEqual(calibration['matching_mirrors'],design['calibration']['matching_mirrors'])
            A,B=substitute_uv(saved['matrix_source'],mirror=mirror)
            field,q,Q,_=rings()
            self.assertEqual(A.base_ring(),field)
            self.assertEqual(B.base_ring(),field)
            numerator=-Q*A+(1+Q)*B if mirror else A-(1+Q)*B
            self.assertEqual(numerator/(Q-1/q),forward_action(saved['matrix_source'],mirror=mirror))
        with self.assertRaisesRegex(ValueError,'no geometric handedness'):
            calibrate(saved['matrix_source']['U'],{0:123},design['geometry'])
        with self.assertRaisesRegex(ValueError,'explicit handedness conflicts'):
            calibrate(saved['matrix_source']['U'],honest,design['geometry'],'plain')

    def test_public_option_cache_and_no_legacy_recovery(self):
        with tempfile.TemporaryDirectory() as directory:
            database=Path(directory)/'operators.sqlite'
            for knot in ('3_1','4_1','5_1','5_2'):
                K=Knot(knot,operator_db=database,workspace=directory)
                P=K.peripheral_operator(recovery='Q',timeout=120)
                self.assertEqual(P.metadata['recovery'],'Q')
                self.assertEqual(P.metadata['coefficient_field'],'Q(q,Q)')
                self.assertEqual(K.peripheral_matrix(recovery='Q').base_ring(),rings()[0])
                old=Operator.from_record(receipt(knot)['design']['stored_A'])
                self.assertEqual(P.op(),old.op().monic())
                self.assertEqual(P(K.J(),1),0)
                with patch('jonesrec._backend.call',side_effect=AssertionError('cache miss')):
                    reopened=Knot(knot,operator_db=database,workspace=directory)
                    self.assertEqual(reopened.peripheral_operator(recovery='Q').op(),P.op())

    def test_worker_bypasses_legacy_matrix_and_saved_operator_shortcuts(self):
        from jonesrec._worker import _compute_peripheral, _compute_peripheral_operator
        import builtins
        original_import=builtins.__import__
        def guarded_import(name,*args,**kwargs):
            if name in ('quantum_longitude','figure_eight_pipeline','annihilation_inputs','minimality.inputs'):
                raise AssertionError('Q recovery imported eigenvalue engine: '+name)
            return original_import(name,*args,**kwargs)
        with patch('jonesrec._worker.engine',side_effect=AssertionError('legacy engine')), \
             patch('builtins.__import__',side_effect=guarded_import):
            for knot,order in [('3_1',2),('4_1',3),('5_1',2),('5_2',4)]:
                data=_compute_peripheral({'recovery':'Q','supplied':{},
                                          'descriptor':{'type':'name','name':knot}})
                data['completed_J_relation']={'record':'must not be loaded'}
                result=_compute_peripheral_operator({'recovery':'Q','matrices':data})
                self.assertEqual(result['recovery'],'Q')
                self.assertEqual(len(result['coefficients']),order+1)
                # Supplied U,V and independent J(2) alone: there is no saved
                # forward action or scalar operator available to this path.
                saved=receipt(knot)
                supplied=_compute_peripheral({'recovery':'Q',
                    'descriptor':{'type':'name','name':knot},
                    'independent_j2':dict(saved['design']['calibration']['honest_J2']),
                    'supplied':{'peripheral':{'source':saved['matrix_source'],
                                             'geometry':saved['design']['geometry']}}})
                self.assertEqual(supplied['forward_action'],data['forward_action'])

    def test_geometry_adapter_does_not_load_an_algebra_engine(self):
        from jonesrec._geometry import geometry
        import snappy
        for knot in ('3_1','4_1','5_1','5_2'):
            with self.subTest(knot=knot):
                data=geometry(knot,link=snappy.Link(knot))
                self.assertEqual(data['presentation'],receipt(knot)['design']['geometry']['presentation'])

    def test_invalid_options_and_cache_separation(self):
        K=Knot('3_1')
        with patch('jonesrec._backend.call',side_effect=AssertionError('invalid option reached backend')):
            with self.assertRaises(ValueError):K.peripheral_operator(recovery='unknown')
            with self.assertRaises(ValueError):K.peripheral_operator('C',recovery='Q')
            with self.assertRaises(ValueError):K.peripheral_matrix(recovery='unknown')
        payload={'matrices':{'artifact_key':'same-matrices'},'descriptor':{'name':'3_1'}}
        self.assertNotEqual(operator_binding(payload),operator_binding(dict(payload,recovery='Q')))


if __name__=='__main__':unittest.main()
