import sys,tempfile,json
from pathlib import Path
sys.path.insert(0,str(Path('research/symbolic_fusion_adaptive_20261017').resolve()))
from extend import witness,continuation
import checkpoints as C
from generic import aa,bb,F,serial_step,L

def test():
    prefix=[['crossing',1,1]];suffix=[['crossing',1,-1]]
    design={'designs':{s:{'diagram':{'instructions':p+[['block_loop',1,2]]+list(reversed(p))}} for s,p in [('U',prefix),('V',prefix+suffix)]}}
    for half in ('left','right'):
        w=witness(design,half)
        colors=(L(0,0,2),L(0,0,2));states={(L(0,0,2),):F(1)}
        c,s=serial_step(colors,states,prefix[0],w['reverse'])
        with tempfile.TemporaryDirectory() as root:
            store=C.Store(root,{'test':1})
            store.save(w['source'],{'colors':[list(v) for v in c],'states':s,'index':1,'complete':True,'peak_states':1})
            h=continuation(store,w);C.atomic(store._head(w['target']),C.canonical(h))
            loaded=store.load(w['target']);assert not loaded['complete'] and loaded['index']==1
            actual=serial_step(tuple(L(*v) for v in loaded['colors']),loaded['states'],suffix[0],w['reverse'])
            expected=serial_step(*serial_step(colors,states,prefix[0],w['reverse']),suffix[0],w['reverse'])
            assert actual==expected
            store.close()
    bad=json.loads(json.dumps(design));bad['designs']['V']['diagram']['instructions'][0]=['crossing',1,-1]
    try:witness(bad,'left')
    except ValueError:pass
    else:raise AssertionError('mismatch accepted')
    print('PASS: exact continuation both orientations; mismatch rejected; target incomplete')
if __name__=='__main__':test()
