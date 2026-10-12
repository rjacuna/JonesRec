"""Mutation checks for exported end-to-end certificates, not producer flags."""
import copy
import json
from trefoil_pipeline import ROOT
from verify_stored_annihilation import verify_payload


def check():
    paths=sorted((ROOT/'aj/data').glob('stored_A_3_1_geometric_*.json'))
    if not paths:raise ValueError('run the 3_1 certificate regression first')
    from certify_stored_annihilation import source_hashes
    records=[json.loads(p.read_text()) for p in paths]
    original=next(d for d in records if d['design']['sources']==source_hashes())
    assert verify_payload(original,rebuild_geometry=False)['stored_A_in_Ann_J']
    def rejected(data,label):
        try:verify_payload(data,rebuild_geometry=False)
        except ValueError:pass
        else:raise AssertionError('accepted corrupted '+label)
    bad=copy.deepcopy(original);bad['H_certificate']['R'][0]='('+bad['H_certificate']['R'][0]+')+1'
    rejected(bad,'H left multiplier')
    bad=copy.deepcopy(original);bad['H_certificate']['actual_C_initial_residuals'][0]='1'
    rejected(bad,'H residual initial')
    bad=copy.deepcopy(original);bad['Habiro_transport']['forcing']='('+bad['Habiro_transport']['forcing']+')+1'
    rejected(bad,'Habiro endpoint')
    bad=copy.deepcopy(original);bad['A_certificate']['R'][0]='('+bad['A_certificate']['R'][0]+')+1'
    rejected(bad,'Jones left quotient')
    print('PASS independent end-to-end replay and rejection of corrupted multiplier, residual initial, Habiro endpoint and Jones quotient',flush=True)


if __name__=='__main__':check()
