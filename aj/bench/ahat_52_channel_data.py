"""Discover/replay the actual-channel 5_2 Ahat flux and emit kernel algebra.

These generated identities certify rational algebra only. Source scalar
normalization, state interpretation and the four upper-tail cells remain
separate obligations; none of these files claims Jones AnnAll.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import load,save,lcm
from bench.ahat_52_channel_state import setup
from rational_identity import flatten_terms,lean_identity


def certificate():
    s,a=setup()
    path=ROOT/'out/holonomic_source/5_2_A_twisted_channel_state_degree22.sobj'
    if path.exists():
        result=load(str(path))
    else:
        target,_=s.target(a)
        denominator=s.R.gen()**2*lcm([f.denominator() for f in target])
        result=s.search_fixed(a,22,[denominator]*s.d,monomial_step=2,linear_solver='singular')
        if result is None: raise ArithmeticError('actual-channel flux not found')
        path.parent.mkdir(parents=True,exist_ok=True)
        save(result,str(path))
    if result['coefficients']!=a or not s.verify(a,result['flux']):
        raise ArithmeticError('stored flux fails exact current-target substitution')
    if any(b(1) for b in result['flux']):
        raise ArithmeticError('lower endpoint does not vanish coordinatewise')
    return s,a,result


def emit():
    s,a,result=certificate()
    target,rho=s.target(a);b=result['flux'];dest=ROOT/'lean/JonesRec/Ore/Check/Ann'
    for j in range(s.d):
        terms=[target[j]]+[-rho*s.p.sk[0](b[i])*s.M[i,j]
                          for i in range(s.d) if s.M[i,j]]+[b[j]]
        flat=flatten_terms(terms)
        assert sum(flat)==0
        namespace=f'A52ChannelProof{j}'
        code=lean_identity(flat,namespace,factor_content=True)
        code=code.replace('import Mathlib\n','import Mathlib\n/-! Rational algebra only; actual source and endpoint assembly is separate. -/\n')
        path=dest/(namespace+'.lean')
        if not path.exists() or path.read_text()!=code:path.write_text(code)
        print(dict(coordinate=j,terms=len(terms),bytes=len(code),path=str(path)),flush=True)
    print(dict(generic_original_vector_identity_verified=True,
               lower_endpoint_zero=True,upper_endpoint_certified=False,
               actual_Jones_AnnAll_proved=False),flush=True)


if __name__=='__main__':emit()
