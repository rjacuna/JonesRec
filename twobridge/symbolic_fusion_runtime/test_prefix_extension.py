import unittest,tempfile,json
import checkpoints as C
from generic import F,L,serial_step
from prefixes import plan

class PrefixExtension(unittest.TestCase):
 def test_extension_both_orientations_and_shared_gc(self):
  short=[['crossing',1,1]];long=short+[['crossing',1,-1]]
  design={'designs':{s:{'diagram':{'instructions':p+[['block_loop',1,2]]+p[::-1]}} for s,p in [('U',short),('V',long)]}}
  reuse=plan(design)
  for half in ('left','right'):
   witness=reuse['U-'+half][1][0]
   self.assertFalse(witness['complete'])
   colors=(L(0,0,2),)*2;states={(L(0,0,2),):F(1)}
   c,s=serial_step(colors,states,short[0],half=='right')
   with tempfile.TemporaryDirectory() as directory:
    store=C.Store(directory,{})
    store.save('U-'+half,{'colors':[list(v) for v in c],'states':s,'index':1,'complete':True})
    self.assertTrue(store.seed_prefix('U-'+half,'V-'+half,witness))
    store.save('U-'+half,{'colors':[],'states':{},'index':2,'complete':True})
    saved=store.load('V-'+half)
    actual=serial_step(tuple(L(*v) for v in saved['colors']),saved['states'],long[-1],half=='right')
    expected=serial_step(*serial_step(colors,states,long[0],half=='right'),long[1],half=='right')
    self.assertEqual(actual,expected);store.close()

if __name__=='__main__':unittest.main()
