"""Independently replay fixed P12 by its forward empty-skein orbit.

The producer uses skew Horner. This verifier computes each E^i empty and
then sums the prescribed left coefficients. No longitude matrix is built.
The result is scoped to the receipt's finite-field skein parameter.
"""
import argparse,json,hashlib
from pathlib import Path
from sage.all import GF,PolynomialRing
from six_three_unboil import K as QX
from skein_store import Store,digest
from trefoil_pipeline import ROOT,DEFAULT_DB
from figure_eight_pipeline import immutable_export


def verify(record):
    verifier_source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    store=Store(DEFAULT_DB);task=record['task'];prepared=store.get(task,'prepared',0)
    prime=record['design']['prime'];A=GF(prime)(record['design']['parameter']);field=A.parent()
    R=PolynomialRing(field,'M');F=R.fraction_field();M=F.gen();Y=PolynomialRing(F,'y');y=Y.gen();rank=7
    kernels={tuple((side,int(j))):Y(list(map(F,p))) for key,p in prepared['colored_kernels'].items() for side,j in [key.split(':')]}
    rows={int(n):Y(list(map(F,p))) for n,p in prepared['slides'].items()}
    operator=json.loads((ROOT/'aj/data/six_three_unboil_8e74e05bc0437ba5.json').read_text())
    if digest(operator)!=record['design']['operator_receipt_sha256']:raise ValueError('operator receipt binding changed')
    def transport(text):
        f=QX(text)
        def ev(p):
            grouped={}
            for (i,j),c in p.dict().items():grouped[2*j]=grouped.get(2*j,field(0))+field(c)*A**(-4*i)
            return F(R(grouped))
        return ev(f.numerator())/ev(f.denominator())
    coefficients=[transport(c) for c in operator['recovered_monic_coefficients']]
    if coefficients!=list(map(F,prepared['coefficients'])):raise ValueError('literal prescribed operator coefficients mismatch')
    S=[Y(1),y]
    for j in range(2,rank):S.append(y*S[-1]-S[-2])
    mu=-M;ratio=-(A**-2*M-A**2/M)/(M-1/M)
    def shift(c):return c.numerator()(A**-2*M)/c.denominator()(A**-2*M)
    def apply(p):
        weights=[F(0)]*rank;remainder=p
        for j in reversed(range(rank)):
            weights[j]=remainder[j];remainder-=weights[j]*S[j]
        if remainder:raise ValueError('fusion basis conversion failed')
        weights=list(map(shift,weights))
        U=sum((c*kernels['U',j] for j,c in enumerate(weights) if c),Y(0))
        V=sum((c*kernels['V',j] for j,c in enumerate(weights) if c),Y(0))
        out=(A*V-U/mu)/(mu-1/mu)/ratio
        while out.degree()>=rank:
            n=out.degree();out-=out[n]*rows[n]
        return out
    orbit=Y(1);total=coefficients[0]*orbit
    for i in range(1,len(coefficients)):
        orbit=apply(orbit);total+=coefficients[i]*orbit
        print('FORWARD ORBIT',i,flush=True)
    actual=[str(total[j]) for j in range(rank)]
    if actual!=record['residual']:raise ValueError('forward orbit and reverse Horner disagree')
    first=json.loads((ROOT/'aj/data/six_three_direct_first_step_65c0962ab2434ea3.json').read_text())
    if record['horner_steps'][0]!=first['step']:raise ValueError('independent early first step disagrees')
    result={'source_task':task,'source_sha256':digest(record),'verifier_sha256':verifier_source,'prepared_sha256':digest(prepared),'zero':not total,
            'independent_forward_orbit_matches_Horner':True,'independent_first_step_matches':True,
            'literal_H_unboiled_operator_matches':True,'generic_identity_proved':False,'actual_J_annihilation_proved':False}
    key=digest(result);store.put(key,'result',0,result)
    print('SAVED',immutable_export('six_three_direct_replay',dict(result,task=key)),flush=True)
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('receipt');args=p.parse_args();verify(json.loads(Path(args.receipt).read_text()))
