"""Run with sage -python -m unittest discover -s tests -p test_notebook_api.py."""
import os
import tempfile
import unittest
from unittest.mock import patch

from jonesrec import Knot, Operator, Certificate, E, Q, q
from jonesrec._algebra import read_coefficient


class NotebookAPI(unittest.TestCase):
    def test_certificate_display_shows_result_without_scope_prose(self):
        for status in ('certified','conditional','open'):
            result=Certificate({'kind':'Minimality','status':status,'scope':'technical qualifications'})
            self.assertEqual(repr(result),'Minimality assuming annihilation: '+status)
            self.assertNotIn('technical qualifications',result._repr_html_())
            self.assertIn(status,result._repr_html_())
            self.assertEqual(result.scope,'technical qualifications')
        rejected=Certificate({'kind':'Annihilation','status':'rejected',
                              'reason':'Nonzero residual <1>.','scope':'technical qualifications'})
        self.assertIn('Nonzero residual <1>.',repr(rejected))
        self.assertIn('Nonzero residual &lt;1&gt;.',rejected._repr_html_())

    def test_separate_certification_defaults_and_options(self):
        K=Knot.from_data('exponential',jones=lambda n:q**(n-1))
        L=Operator(E-q,knot=K)
        calls=[]
        def certify(operation,payload,**options):
            calls.append((operation,payload,options))
            return {'kind':operation,'status':'certified','scope':'dispatch test'}
        with patch('jonesrec._backend.call',side_effect=certify):
            self.assertTrue(L.certify_annihilation().verified)
            self.assertTrue(L(K.J()).certify_minimality().verified)
            self.assertEqual(calls[-1][1]['backend'],'auto')
            self.assertEqual(calls[-1][1]['specialization'],2)
            self.assertTrue(calls[-1][1]['assume_annihilation'])
            self.assertTrue(calls[-1][1]['generic_sequence'])
            self.assertEqual([call[0] for call in calls],['annihilation','minimality'])
            self.assertFalse(hasattr(K,'verify'))
            self.assertFalse(hasattr(__import__('jonesrec'),'Verification'))
            L(K.J()).certify_minimality(backend='ore-specialized')
            self.assertEqual(calls[-1][1]['backend'],'ore-specialized')
            L(K.J()).certify_minimality(backend='qhyper',max_degree=6,timeout=30,verbose=True)
            self.assertEqual(calls[-1][1]['backend'],'qhyper')
            self.assertEqual(calls[-1][1]['max_degree'],6)
            self.assertEqual(calls[-1][2],{'timeout':30,'verbose':True})

    def test_general_operator_sequence_minimality(self):
        # An exact rational-valued sequence, unrelated to any knot. Starting at
        # n=3 checks both recurrence reindexing and returned operator transport.
        f=lambda n:q**(n*(n-1)//2)/(1-q)
        L=Operator(E-Q)
        self.assertFalse(hasattr(L,'certify_minimality'))
        self.assertIs(L(f).function,f)
        with tempfile.TemporaryDirectory() as directory:
            result=L(f).certify_minimality(start=3,workspace=directory,backend='ore-specialized')
            self.assertEqual(result.status,'conditional')
            self.assertFalse(result.verified)
            self.assertTrue(result.details['certificate']['conditional_minimality_verified'])
            self.assertNotIn('stored operator annihilating J',result.scope)
            self.assertIn('supplied sequence',result.scope)
            minimal=result.minimal_operator()
            self.assertEqual(minimal.order(),1)
            self.assertEqual(minimal(f,3),0)
            self.assertEqual(minimal.op(),L.op())
            self.assertTrue(os.path.isfile(result.path))
            text=repr(result)
            self.assertIn('Minimality assuming annihilation:',text)
            self.assertIn('Nonzero sequence: f(3)',text)
            self.assertIn('Remaining proper right-factor degrees: []',text)
        self.assertEqual(L(f)(3),0)

    def test_skew_relation_and_action(self):
        self.assertEqual(E*Q, q*Q*E)
        from ore_algebra import OreAlgebra
        from jonesrec._algebra import rings
        field=rings()[0]
        wrong=OreAlgebra(field,('E',{field.ring().gen(1):field.ring().gen(1)+1},{}))
        with self.assertRaises(ValueError): Operator(wrong.gen())
        sequence=Knot.from_data('exponential',jones=lambda n:q**(n-1)).J()
        self.assertEqual(Operator(E-q)(sequence,3),0)
        self.assertEqual(Operator(Q)(sequence,3),q**5)
        self.assertEqual(sequence.values(1,4),[1,q,q**2])
        with self.assertRaises(ValueError): sequence(0)
        with self.assertRaises(ZeroDivisionError): Operator([1/(Q-q)])(sequence,1)

    def test_records_round_trip_and_validation(self):
        raw={'kind':'A','order':1,'coefficients':[[0,1,2,3],[1,0,0,1],[0,1,2,-1]]}
        op=Operator.from_record(raw)
        self.assertEqual(tuple(map(read_coefficient,op.coefficients())),(2*q*Q,1))
        self.assertEqual(Operator.from_record(op._record()[0]).op(),op.op())
        raw['coefficients'][0][3]=100
        self.assertEqual(read_coefficient(op.coefficients()[0]),2*q*Q)
        with self.assertRaises(ValueError): Operator.from_record(raw,operator_class='H')
        with self.assertRaises(ValueError): Operator.from_record({'order':2,'coefficients':[[0,0,0,1]]})
        with self.assertRaises(ValueError): Operator({(1,0.5,0):1})

    def test_rational_normalization_and_printing(self):
        op=Operator([1/(1-Q),q/(Q-q)])
        record, multiplier=op._record()
        reconstructed=Operator.from_record(record)
        public_multiplier=multiplier(q,Q/q)
        self.assertEqual(reconstructed.op(),public_multiplier*op.op())
        before=op.op()
        self.assertIn('frac',op._latex_())
        self.assertTrue(op._repr_latex_().startswith('$'))
        for style in ('unicode','ascii','latex'):
            self.assertTrue(op.pretty(style=style))
        self.assertEqual(op.op(),before)

    def test_safe_expression_reader(self):
        self.assertEqual(read_coefficient('q^2/(1-Q)'),q**2/(1-Q))
        self.assertEqual(read_coefficient('+'.join(['q']*2000)),2000*q)
        for value in ("__import__('os')",'q.__class__','open("file")'):
            with self.assertRaises((ValueError,TypeError)): read_coefficient(value)

    def test_input_and_result_isolation(self):
        values={1:{0:1},2:{1:1}}
        K=Knot.from_data('copy',jones=values)
        with self.assertRaises(ValueError): Knot.from_data('bad',jones={1:{0:1.5}})
        values[2][1]=99
        self.assertEqual(K.J()(2),q)
        c=Certificate({'status':'certified','scope':'exact'})
        c.details['status']='rejected'
        self.assertTrue(c.verified)
        with self.assertRaises(TypeError): bool(c)
        self.assertNotEqual(Knot.from_braid([1,1,1],name='same').workspace,
                            Knot.from_braid([-1,-1,-1],name='same').workspace)
        with self.assertRaises(ValueError): Knot.from_braid([1],strands=3)
        with self.assertRaises(ValueError): Knot.from_braid([0])
        with self.assertRaises(ValueError): Knot.from_two_bridge(4,1)

    def test_stored_trefoil_end_to_end(self):
        with tempfile.TemporaryDirectory() as tmp:
            K=Knot('3_1',workspace=tmp)
            cwd=os.getcwd()
            J=K.J(); L=K.operator()
            self.assertEqual(J(2),q+q**3-q**4)
            self.assertEqual(L(J,1),0)
            self.assertEqual(K.C()(2),q**5)
            self.assertEqual(K.U().dimensions(),(2,2))
            self.assertEqual(K.V().dimensions(),(2,2))
            self.assertEqual(K.peripheral_matrix().dimensions(),(2,2))
            self.assertEqual(K.peripheral_operator()(J,1),0)
            self.assertTrue(L.certify_annihilation().verified)
            H=K.operator('H')
            self.assertEqual(H(K.C(),0),0)
            self.assertTrue(H.certify_annihilation().verified)
            self.assertFalse((L+1).certify_annihilation().verified)
            self.assertEqual(L(J).certify_minimality().status,'conditional')
            self.assertEqual(os.getcwd(),cwd)
            self.assertIn('E',L.pretty())
            from sage.all import latex
            self.assertEqual(L._latex_(),latex(L.polynomial()))

    def test_guess_is_not_a_certificate(self):
        K=Knot.from_data('exponential',jones=lambda n:q**(n-1))
        L=K.guess(terms=24,max_order=1,max_degree=1)
        self.assertEqual(L.metadata['status'],'guessed')
        self.assertEqual(L(K.J(),3),0)

    def test_braid_constructor_with_sage_preparser(self):
        from sage.all import Integer
        from sage.repl.preparse import preparse
        scope={'Knot':Knot,'Integer':Integer}
        exec(preparse("K=Knot.from_braid([1,1,1],strands=2)"),scope)
        self.assertEqual(scope['K'].J()(2),q+q**3-q**4)

    def test_exact_integer_json_transport(self):
        from sage.all import Integer, QQ
        from jonesrec._backend import json_data
        import json
        large=Integer(2)**100
        self.assertEqual(json.loads(json.dumps(json_data({Integer(3):[large]}))),
                         {'3':[2**100]})
        with self.assertRaises(TypeError): json_data(QQ(1)/2)
        record={'order':Integer(1),'coefficients':[[Integer(0),0,1,-1],[1,0,0,1]]}
        self.assertEqual(Operator.from_record(record).op(),E-q)


if __name__=='__main__': unittest.main()
