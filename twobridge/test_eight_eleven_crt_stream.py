"""Check descending stream publication against the full Ore quotient."""
from sage.all import GF,PolynomialRing
from ore_crt_division import product,divide,encode,decode,pack,unpack,shift
import eight_eleven_crt_race as race


class MemoryStore:
    def __init__(self):self.data={}
    def get(self,t,k,s):return self.data.get((t,k,str(s)))
    def slots(self,t,k):return [s for tt,kk,s in self.data if (tt,kk)==(t,k)]
    def put(self,t,k,s,v):
        key=t,k,str(s)
        if key in self.data:assert self.data[key]==v,'immutable conflict'
        self.data[key]=v


def run():
    F=PolynomialRing(GF(101),names=('q','x')).fraction_field();q,x=map(F,F.ring().gens())
    S=[x]+[F(0)]*11+[F(1)];A=product([-q,F(1)],S)
    R0=[F(0)]*26+[q+x,x];D=product(R0,A)
    for i,c in enumerate(S):D[i]+=c
    expected=product([-q,F(1)],R0);expected[0]+=1
    expected=[c/shift(D[-1],1) for c in expected]
    store=MemoryStore();worker='test-worker';race.PARENT='test-parent'
    store.put(worker,'input',0,{'strategy':'inhomogeneous-first','prime':101})
    store.put(race.PARENT,'forcing',0,'x')
    store.put(race.PARENT,'coefficient',24,'(x)/(q^16)')
    snapshots=[]
    def save(i,state):snapshots.append((i,state))
    got,rem=divide(D,A,save=save);assert got==R0 and rem==S
    stream=race.StreamingQuotients(store)
    for i,state in snapshots:
        store.put(worker,'inhomogeneous_division',i,pack(state))
        target=stream.refresh(worker)
        assert store.get(target,'result',0) is None
        for j in range(max(1,i),29):
            assert decode(unpack(store.get(target,'quotient',j)),F)==expected[j]
    for j,c in enumerate(expected):store.put(worker,'quotient',j,pack(encode(c)))
    store.put(worker,'result',0,{'remainder_zero':True,'product_verified':True})
    target=stream.refresh(worker)
    assert len(store.slots(target,'quotient'))==29
    assert store.get(target,'result',0)['product_verified']
    cohort_store=MemoryStore()
    for task,den in [('good-a',[[0,0,1]]),('bad',[[0,1,1]]),('good-b',[[0,0,1]])]:
        cohort_store.put(task,'quotient',0,pack([[[0,0,1]],den]))
    assert race.reconstruction_cohorts(cohort_store,['bad','good-b','good-a'])[0]==['good-a','good-b']
    print('PASS streamed quotient suffixes equal full Ore quotient; immutable replay; result waits for complete certificate')


if __name__=='__main__':run()
