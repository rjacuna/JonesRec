"""Replay a stored-A certificate from geometry and exact coefficients.

Producer success flags are not proof inputs. Initial values are recomputed
from the original zero-extended trace equation, with no cached prefix and
no stored recurrence. Adjoint transport and Ore division are reconstructed.
"""
import argparse
import hashlib
import json
import tempfile
from pathlib import Path
from sage.all import QQ,PolynomialRing
from annihilation_inputs import load,stored_operator
from annihilation_trace import ForwardTrace,ore_product
from certify_stored_annihilation import source_hashes,to_q,unboil,certify_a
from newton_trace_intertwiner import check_uniform_Newton_identity
from skein_store import Store,digest
from trefoil_pipeline import DEFAULT_DB
from figure_eight_pipeline import immutable_export
from annihilation_checks import orbit_rows,implementation_manifest


def verify_payload(data,rebuild_geometry=True):
    design=data['design'];trace=design['trace'];knot=design['knot']
    if design['sources']!=source_hashes():raise ValueError('producer source version differs; use its preserved checkout')
    if digest(design)!=data['task']:raise ValueError('task does not bind the supplied design')
    if rebuild_geometry:
        if trace['geometric_provenance_scope'].startswith('supplied'):
            raise ValueError('external geometric trace requires its own provenance verifier')
        replay=load(knot,trace['presentation'],trace['independent_braid'])
        if replay!=trace:raise ValueError('geometric inputs differ on replay')
    Hstored=stored_operator(knot,'C',revision=design['stored_H']['revision'])
    Astored=stored_operator(knot,'A',revision=design['stored_A']['revision'])
    if Hstored!=design['stored_H'] or Astored!=design['stored_A']:
        raise ValueError('certificate does not bind its pinned operator revisions')
    S=ForwardTrace(trace['U_polynomial_in_z'],trace['initial']);S.verify_transition()
    check_uniform_Newton_identity()
    H=[sum(S.K(c)*S.q**e*S.s**j for b,j,e,c in Hstored['coefficients'] if b==i)
       for i in range(Hstored['order']+1)]
    hcert=data['H_certificate'];R=list(map(S.K,hcert['R']))
    if len(R)-1!=hcert['R_order'] or not R[-1]:raise ValueError('invalid multiplier order')
    P=ore_product(R,H,S.shift,S.K(0))
    if P!=list(map(S.K,hcert['R_H'])):raise ValueError('invalid left-multiple product')
    orbit_rows(S,H,R,saved=hcert.get('orbit_witness'))
    # Induction solves for the residual using R; H is only evaluated.
    S.regular(R[-1],True);S.regular(H[-1]);S.regular(S.beta,True)
    for c in {str(c.denominator()):c for c in S.T.list()+R+H}.values():S.regular(c)
    prefix=S.prefix(max(len(R)+Hstored['order']-1,Hstored['order']))
    residuals=[]
    for k in range(len(R)-1):
        residual=sum(S.at(c,k)*prefix[k+i][0] for i,c in enumerate(H))
        if residual:raise ValueError('nonzero independently recomputed H residual')
        residuals.append(str(residual))
    if residuals!=hcert['actual_C_initial_residuals']:
        raise ValueError('recorded H residual prefix differs')
    Q=PolynomialRing(QQ,'q').fraction_field()
    seeds=[to_q(v[0],S,Q) for v in prefix[:Hstored['order']]]
    with tempfile.TemporaryDirectory() as temporary:
        store=Store(Path(temporary)/'replay.sqlite')
        K,q,x,P,transport=unboil(Hstored,seeds,store,'replay')
        if transport!=data['Habiro_transport']:raise ValueError('Habiro certificate differs on reconstruction')
        acert=certify_a(S,Astored,K,q,x,P,store,'replay',quotient=data['A_certificate']['R'])
        if acert!=data['A_certificate']:raise ValueError('stored A certificate differs on reconstruction')
    return {'knot':knot,'stored_H_revision':Hstored['revision'],'stored_A_revision':Astored['revision'],
            'H_left_multiplier_order':len(R)-1,'Jones_left_multiplier_order':acert['R_order'],
            'original_trace_transition_replayed':True,'all_index_leading_regularity_replayed':True,
            'actual_C_prefix_independently_recomputed':True,
            'Habiro_transport_reconstructed':True,'Ore_factorization_reconstructed':True,'exact_quotient_product_independently_checked':True,
            'geometric_kernel_evaluation_is_input_assumption':True,
            'actual_J_residual_prefix_independently_recomputed':True,'stored_A_in_Ann_J':True,
            'lean_certified':False}


def run(path):
    data=json.loads(Path(path).read_text());checks=verify_payload(data)
    result={'schema':'stored-A-geometric-independent-replay-v2','certificate_sha256':digest(data),
            'verifier_sha256':digest(implementation_manifest()),'checks':checks}
    task=digest({'schema':result['schema'],'certificate':result['certificate_sha256'],
                 'source':result['verifier_sha256']})
    Store(DEFAULT_DB).put(task,'result',0,result)
    print('SAVED',immutable_export('stored_A_'+checks['knot']+'_replayed',result),flush=True)
    return result


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('certificate',nargs='+')
    for path in ap.parse_args().certificate:run(path)
