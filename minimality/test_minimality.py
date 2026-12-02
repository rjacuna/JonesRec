"""Soundness tests: exact Ore orientation, universal reconstruction and family coverage."""
import copy
import tempfile
import unittest
from pathlib import Path
from sage.all import matrix,vector
from .algebra import *
from .sequence import Sequence,regular_from
from .factors import direct_class,adjoint_class,rational_coboundary,merge_classes,cyclic_lift
from .casoratian import sample,interpolate,build,evaluate
from .storage import Store,digest


class AlgebraTests(unittest.TestCase):
    def test_discovery_replay_is_optional_witness_check_is_mandatory(self):
        from .serial import finish_search,check_modular
        from unittest.mock import Mock,patch
        runner=Mock()
        self.assertEqual(finish_search('proof.json',runner=runner),'not-requested')
        runner.assert_not_called()
        self.assertEqual(finish_search('proof.json',True,runner),'passed')
        self.assertEqual(runner.call_args.args[0][:2],['verify','proof.json'])
        with patch('minimality.serial.subprocess.run') as checker:
            check_modular('witness.json')
            self.assertEqual(checker.call_args.args[0],['sage','-python','aj/mincert_check.py','witness.json'])
            self.assertTrue(checker.call_args.kwargs['check'])

    def test_assumed_annihilation_stays_conditional(self):
        from .inputs import conditional_result
        r={'annihilation':{'verified':False,'assumed':True},'status':'minimal',
           'minimality_verified':True,'checking_scope':'exact algebra'}
        conditional_result(r)
        self.assertEqual(r['status'],'conditional-minimal')
        self.assertFalse(r['minimality_verified'])
        self.assertTrue(r['conditional_minimality_verified'])
        self.assertFalse(r['annihilation']['verified'])
        r['status']='open';conditional_result(r)
        self.assertFalse(r['conditional_minimality_verified'])

    def test_longitude_inverse_uses_each_column_once(self):
        import importlib.machinery,importlib.util,json
        from unittest.mock import patch
        from .storage import ROOT
        from .inputs import DEFAULTS
        loader=importlib.machinery.SourceFileLoader('minimality_longitude_optimization_test',str(ROOT/'twobridge/certify_knot.sage'))
        spec=importlib.util.spec_from_loader(loader.name,loader)
        module=importlib.util.module_from_spec(spec);loader.exec_module(module)
        receipt=json.loads((ROOT/DEFAULTS['4_1']).read_text())
        design=receipt['design'];cal=design['calibration']
        handedness=('mirror' if cal['mirror'] else 'plain') if 'explicit' in cal.get('justification','') else None
        with patch.object(module,'inverse_identity_column',wraps=module.inverse_identity_column) as counted:
            E,_=module.forward(receipt['matrix_source'],'4_1',dict(cal['honest_J2']),design['geometry'],handedness)
            self.assertEqual(counted.call_count,2*E.nrows())
        self.assertEqual(module.encode_matrix(E),receipt['forward_action'])

    def test_optimized_shift_and_remainder(self):
        a=F((q**3+2*Q**2)/(3*q+Q))
        for n in (-7,-1,0,1,4,16):
            expected=F(a.numerator()(q,q**n*Q))/F(a.denominator()(q,q**n*Q))
            self.assertEqual(sigma(a,n),expected)
            self.assertEqual(sigma(sigma(a,n),-n),a)
        A=[F(Q+q),F(1)];T=[a,F(1)];P=product(T,A)
        self.assertTrue(verify_product(P,T,A))
        P[0]+=1
        self.assertFalse(verify_product(P,T,A))
        self.assertTrue(verify_product(P,T,A,[1]))

    def test_ore_sigma_patch_and_fallback(self):
        from aj import ore_patch
        from ore_algebra.ore_algebra import Sigma_class
        ore_patch.install()
        self.assertEqual(Sigma_class(QQ,{})(QQ(7),-2),7)
        U=PolynomialRing(QQ,'x');x=U.gen();Kx=U.fraction_field()
        for ring in (U,Kx):
            S=Sigma_class(ring,{ring(x):ring(2*x)})
            a=ring(x+1) if ring==U else ring((x+1)/(x+2))
            for n in (-3,0,1,4):self.assertEqual(S(a,n),a(QQ(2)**n*x))
        S=Sigma_class(U,{x:x+1});self.assertEqual(S(x**2,2),(x+2)**2)
        M=PolynomialRing(QQ,names=('x','y'));x,y=M.gens()
        S=Sigma_class(M,{x:2*x,y:1-y})
        self.assertEqual(S(x+y,2),4*x+y)

    def test_nonconstant_multi_prime_interpolation(self):
        from .casoratian import crt_join,reconstruct,previous_prime
        h=10**30+7;table=[];modulus=0;profile=None;p=536870909
        for _ in range(9):
            self.assertLess(p,2**29)
            samples=[{'p':p,'g':g,'z':z,'order':1,
                      'relation':[(h*(g*z+2)*pow(g+z,-1,p))%p,1]}
                     for g in (17,54,91,128,165) for z in (29,100,171,242,313)]
            image=interpolate(samples,1,1)
            shape={key:image[key] for key in ('order','cells','denominator_pivot')}
            if profile is not None:self.assertEqual(shape,profile)
            profile=shape;table,modulus=crt_join(table,modulus,image['coefficients'],p)
            p=int(previous_prime(p))
        W=reconstruct(table,modulus,profile)
        self.assertEqual(W,[F(h*(q*Q+2)/(q+Q)),F(1)])

    def test_numeric_specialization_is_exclusion_only(self):
        from .numeric import run,specialize
        from .sequence import K
        P=product([-2,1],[-3,1])
        anchors={n:K(2**n+(q-2)*3**n) for n in range(8)}
        result=run(P,anchors,{'verified':True,'valid_from':0},{'test':'specialized extra annihilator'},2)
        self.assertEqual(result['status'],'open')
        self.assertFalse(result['orders']['1']['excluded'])
        hypothesis,_=specialize([F(1),F(q-2)],2)
        self.assertFalse(hypothesis['horizontal'])

    def test_noncommutative_adjoint_factor(self):
        X=[1+Q,1];B=[-q*Q,1];P=product(X,B)
        a=-1/(1+q*Q)
        self.assertFalse(divide(adjoint(P),[-a,1])[1])
        xx,bb=left_cofactor(P,a);self.assertEqual(product(xx,bb),P)
        with self.assertRaises(ValueError):left_cofactor(P,-1/(1+Q))

    def test_trailing_normalization(self):
        P=[0,-1,1];G,v=ordinary(P)
        self.assertEqual(v,1);self.assertEqual(G,[-1,1])
        self.assertEqual(ordinary([0,Q,q])[0],[Q/q**2,1])
        with self.assertRaises(ValueError):casoratian_vectors(P,2,2)

    def test_specialization_content_and_endpoint(self):
        P=[(q-1)**2*(Q+1),(q-1)**3,(q-1)**2]
        c=classical(P);self.assertTrue(c['horizontal']);self.assertTrue(c['irreducible'])
        self.assertEqual(c['valuation'],2)
        c=classical([1,1,q-1]);self.assertFalse(c['horizontal']);self.assertEqual(c['admissible_orders'],[1])

    def test_wire_tampering(self):
        a=F(q**-3*Q/(Q+1));self.assertEqual(decode(encode(a)),a)
        with self.assertRaises(ValueError):decode({'num':[],'den':[]})
        with self.assertRaises(ValueError):decode({'num':[[0,0,'evil',1]],'den':[[0,0,1,1]]})

    def test_modular_universal_binding(self):
        P=product([-2,1],product([-3,1],[-5,1]));k=2
        s=sample(P,k,101,2,3);V=casoratian_vectors(P,k,s['order']+1)
        for I in range(len(V[0])):
            self.assertEqual(sum(s['relation'][t]*evaluate(V[t][I],2,3,101) for t in range(len(V)))%101,0)
        W=[-900,300,-31,1];self.assertTrue(verify_universal(P,k,W))
        with self.assertRaises(ValueError):verify_universal(P,k,[-899,300,-31,1])
        with self.assertRaises(ValueError):sample(P,k,101,1,3)

    def test_crt_and_resume(self):
        P=product([-2,1],product([-3,1],[-5,1]))
        with tempfile.TemporaryDirectory() as d:
            st=Store(Path(d)/'facts.sqlite');task=digest({'P':encode_op(P),'k':2})
            a=build(P,2,st,task,start_degree=0,max_degree=1)
            self.assertTrue(verify_universal(P,2,decode_op(a['operator'])))
            b=build(P,2,st,task,start_degree=0,max_degree=1);self.assertEqual(a,b)
            with self.assertRaises(ValueError):st.put(task,'sample','bad',{'x':1});st.put(task,'sample','bad',{'x':2})

    def test_crt_large_coefficient_height(self):
        # More than four 29-bit primes are required; support stays degree zero.
        c=F(10**40+7)
        P=product([-c,1],product([-3,1],[-5,1]))
        result=build(P,2,start_degree=0,max_degree=0)
        self.assertEqual(result['verification'],'exact-universal-identity')
        self.assertGreater(len(result['primes']),4)
        self.assertTrue(verify_universal(P,2,decode_op(result['operator'])))

    def test_crt_unlucky_first_prime(self):
        c=F(536870909+6)
        P=product([-2,1],product([-3,1],product([-4,1],[-c,1])))
        result=build(P,2,start_degree=0,max_degree=0)
        self.assertEqual(len(result['operator']),7)
        self.assertNotIn(536870909,result['primes'])
        self.assertTrue(verify_universal(P,2,decode_op(result['operator'])))

    def test_dual_factor_translation(self):
        T=[1+Q,q*Q,1];G=[-Q,1];P=product(T,G)
        Bdual=[sigma(T[2-j],j) for j in range(3)]
        B=dual_right_factor(P,Bdual)
        self.assertEqual(B,monic(G));self.assertFalse(divide(P,B)[1])

    def test_bivariate_casoratian_reconstruction(self):
        from .casoratian import reconstruct
        P=lclm([-2*Q,1],lclm([-3*Q,1],[-5*Q,1]))
        expected=[-900*q**9*Q**6,300*q**8*Q**4,-31*q**5*Q**2,1]
        self.assertTrue(verify_universal(P,2,expected))
        samples=[sample(P,2,536870909,17+37*i,29+71*j)
                 for i in range(15) for j in range(21)]
        image=interpolate(samples,9,6)
        W=reconstruct(image['coefficients'],image['p'],image)
        self.assertEqual(W,list(map(F,expected)))

    def test_open_direct_search_allows_adjoint(self):
        from .pipeline import run
        from .sequence import K
        P=product([-2,1],[-3,1])
        class Worker:
            identity={'test_backend':'direct incomplete, adjoint positive'}
            calls=[]
            def search(self,A,mode='all'):
                self.calls.append(mode)
                if mode=='all':return {'status':'open','classes':[],'reason':'incomplete direct diagnostic'}
                return {'status':'partial','classes':[{'base_ratio':encode(F(1)/3),'basis':[encode(1)]}]}
        worker=Worker()
        result=run(P,{n:K(2**n) for n in range(8)},{'verified':True},{'test':'alternative route'},worker)
        self.assertEqual(result['status'],'minimal')
        self.assertEqual(len(result['final_operator']),2)
        self.assertIn('one',worker.calls)

    def test_cofactor_shortcut_is_structural(self):
        from .pipeline import run
        P=product([-2,1],product([-3,1],[-5,1]))
        class Worker:
            identity={'test_backend':'exact split constant operators'}
            def search(self,A,mode='all'):
                cs=[]
                # All constant roots are supplied; distinct constants are
                # inequivalent over QQ(q)(Q), so there are no missing families.
                for a in [F(2),F(3),F(5),F(1)/2,F(1)/3,F(1)/5]:
                    if not divide(A,[-a,1])[1]:
                        cs.append({'base_ratio':encode(a),'basis':[encode(1)]})
                return {'status':'complete' if mode=='all' else 'partial',
                        'classes':cs if mode=='all' else cs[:1]}
        from .sequence import K
        values={n:K(2**n+3**n) for n in range(10)}
        result=run(P,values,{'verified':True},{'test':'cofactor counterexample'},Worker())
        self.assertEqual(result['status'],'minimal')
        self.assertEqual(len(result['final_operator']),3)
        self.assertEqual(result['stages'][0]['orders']['1']['excluded'],True)
        self.assertEqual(result['stages'][0]['orders']['1']['no_first_order_right_factor'],False)

    def test_coboundary_and_class_merge(self):
        for b in [Q,Q**-2,(1+Q)/(1+q**2*Q)]:
            c=sigma(b)/b;r=rational_coboundary(c);self.assertEqual(sigma(r)/r,c)
        self.assertIsNone(rational_coboundary(-1))
        self.assertIsNone(rational_coboundary(Q+1))
        cs=[{'base_ratio':encode(2),'basis':[encode(1)]},
            {'base_ratio':encode(2*q),'basis':[encode(1)]}]
        joined=merge_classes(cs);self.assertEqual(len(joined),1);self.assertEqual(len(joined[0]['basis']),2)

    def test_direct_parameter_family(self):
        # f=1+q^n is hypergeometric; neither basis solution alone equals f.
        P=product([-1,1],[-q,1]);seq=Sequence(P,{0:2,1:1+q})
        cls={'base_ratio':encode(1),'basis':[encode(1),encode(Q)]}
        result,G=direct_class(P,cls,seq)
        self.assertIsNotNone(G);self.assertTrue(result['reduction_window']['annihilates_germ'])
        self.assertEqual(-G[0],(1+q*Q)/(1+Q))

    def test_adjoint_family(self):
        P=[q,-(1+q),1];seq=Sequence(P,{0:2,1:1+q})
        cls={'base_ratio':encode(1),'basis':[encode(1),encode(1/Q)]}
        result,B=adjoint_class(P,cls,seq)
        self.assertIsNotNone(B);self.assertTrue(seq.test(B)['annihilates_germ'])

    def test_late_singularity_nonzero_germ(self):
        # A long initial zero prefix is not a nonzero/zero germ certificate.
        P=[-(Q-q**5),Q-q**5];seq=Sequence(P,{n:0 for n in range(6)}|{6:1})
        self.assertEqual(regular_from(P[0]),6)
        self.assertEqual(seq.nonzero()['index'],6)
        test=seq.test([1]);self.assertFalse(test['annihilates_germ'])

    def test_certified_start_propagation(self):
        seq=Sequence([-1,1],{5:2},valid_from=5)
        self.assertEqual(seq.value(8),2)
        self.assertEqual(seq.nonzero()['index'],5)
        with self.assertRaises(ValueError):seq.value(4)

    def test_cyclic_lift(self):
        P=product([-2,1],product([-3,1],[-5,1]))
        lift,B=cyclic_lift(P,2,F(6))
        self.assertEqual(lift['status'],'factor');self.assertFalse(divide(P,B)[1])
        lift,_=cyclic_lift(P,2,F(7));self.assertEqual(lift['status'],'excluded')


if __name__=='__main__':unittest.main()
