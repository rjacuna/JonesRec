"""Exact denominator-clearing substitution against the original field map."""
import random,unittest
from sage.all import vector,matrix
from quantum_longitude import FM,TM,KM,M,tm,shift_meridian,semilinear_apply,laurent_sum,rational_dot,inverse_identity_column


def previous(c,sign):
 c=FM(c)
 def sub(p):return sum((FM(a)(M=tm**(2*sign)*M)*tm**i for i,a in enumerate(p.list())),FM(0))
 return sub(c.numerator())/sub(c.denominator())

class MeridianShiftTests(unittest.TestCase):
 def test_cleared_dot_matches_field_and_rejects_false_identity(self):
  rng=random.Random(891)
  for _ in range(30):
   def term():
    return (rng.randrange(-3,4)*tm**2+M+rng.randrange(-3,4))/(tm+M**2+rng.randrange(1,5))
   a=[term() for _ in range(4)];b=[term() for _ in range(4)]
   expected=sum((x*y for x,y in zip(a,b)),FM(0))
   self.assertEqual(rational_dot(a,b),expected)
   self.assertTrue(rational_dot(a,b,equals=expected))
   self.assertFalse(rational_dot(a,b,equals=expected+1))
  self.assertEqual(rational_dot([],[]),0)
  self.assertTrue(rational_dot([],[],equals=0))
  self.assertFalse(rational_dot([],[],equals=1))
  with self.assertRaises(ValueError):rational_dot([1],[])
 def test_semilinear_inverse_columns(self):
  A=matrix(FM,[[M,0],[0,tm/M]])
  for sign in (-1,1):
   B=A.inverse().apply_map(lambda c:shift_meridian(c,-sign))
   for j in range(2):self.assertTrue(inverse_identity_column(A,B,j,sign))
   B[0,0]+=1
   self.assertFalse(inverse_identity_column(A,B,0,sign))

 def test_laurent_sum_matches_termwise_field_arithmetic(self):
  rng=random.Random(937)
  cases=[{}, {(0,0):0}, {(-7,3):2,(4,-9):-3,(0,0):5}]
  for _ in range(30):
   cases.append({(rng.randrange(-12,13),rng.randrange(-12,13)):rng.randrange(-20,21) for _ in range(40)})
  for terms in cases:
   before=dict(terms)
   self.assertEqual(laurent_sum(terms),sum((FM(c)*tm**i*M**j for (i,j),c in terms.items()),FM(0)))
   self.assertEqual(terms,before)
  with self.assertRaises(TypeError):laurent_sum({(.5,1):2})
 def test_exact_fraction_transport_and_inverse(self):
  rng=random.Random(12491)
  cases=[FM(0),FM(1),FM(M),FM(tm),1/(M**3*tm**4),
         (tm**5/(M+1)+tm/(M**2-1)+1/M)/(tm**3/(M-2)+1/(M+3))]
  for _ in range(30):
   def poly():
    return TM([KM(sum(rng.randrange(-3,4)*M**j for j in range(4)))/KM(1+M**rng.randrange(1,5)) for i in range(5)])
   a,b=poly(),poly();cases.append(FM(a)/FM(b or 1))
  for c in cases:
   for sign in (-1,1):
    actual=shift_meridian(c,sign)
    self.assertEqual(actual,previous(c,sign))
    self.assertEqual(shift_meridian(actual,-sign),c)
 def test_matrix_action_and_invalid_sign(self):
  A=matrix(FM,[[1,tm/M],[M,1/tm]])
  v=vector(FM,[1/(M+tm),tm/(M**2-1)])
  for sign in (-1,1):self.assertEqual(semilinear_apply(A,v,sign),A*vector(FM,[previous(c,sign) for c in v]))
  with self.assertRaises(ValueError):shift_meridian(1,0)
  with self.assertRaises(ValueError):semilinear_apply(A,v,0)

if __name__=='__main__':unittest.main()
