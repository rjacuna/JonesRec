import gzip,json,sys,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import graph_bracket as G
import structural_burden as B
from compact import encode,decode,make_plan,transition

class CompactTests(unittest.TestCase):
    def test_large_signed_winding_and_many_ports(self):
        ports=tuple(range(300));key=tuple((i,i+1,10**50 if i==0 else -129,0) for i in range(0,300,2))
        self.assertEqual(decode(encode(key,ports),ports),key)
    def test_every_reachable_transition_of_small_saved_diagram(self):
        path=ROOT/'research/burden_expanded_52_20261015/final.json.gz'
        rows=json.loads(gzip.decompress(path.read_bytes()))['records']
        for row in sorted(rows,key=lambda r:len(r['selected_spec']['order']))[:3]:
            spec=row['selected_spec'];edges=B.U.edges_of(spec);states={()};done=set()
            for v in spec['order']:
                plan=make_plan(edges,done,v)
                from compact import boundary
                old=boundary(edges,done);new=boundary(edges,done|{v});following=set()
                for key in states:
                    code=encode(key,old);self.assertEqual(decode(code,old),key)
                    for which,(exponent,pair) in enumerate(B.PAIRS):
                        target,loops=G.step_match(key,v,pair,edges,done)
                        actual,observed=transition(code,plan,which)
                        self.assertEqual(decode(actual,new),target);self.assertEqual(observed,tuple(loops))
                        following.add(target)
                states=following;done.add(v)

if __name__=='__main__':unittest.main()
