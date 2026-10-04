"""Kernel-bind canonical constant residues to checked actual source leaves.

This bounded linear-orbit backend checks exact scalar equality; producer
residues are never premises. Quadratic orbits require polynomial aliases.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]


def export(certificate,manifest,output_root=None):
    destination_root=ROOT if output_root is None else output_root.resolve()
    d=json.loads(certificate.read_text())
    if d['format']!='small-orbit-leading-source-integral-identities/1' or d['bank']!='A':
        raise ValueError('actual A source certificate required')
    if manifest.exists():
        raise FileExistsError('preserve manifest')
    modules=[]
    for r in d['records']:
        if r['orbit_index']!=0 or len(r['residue_integer'])!=1:
            raise ValueError('this alias backend is bounded to actual A0 constants')
        step,col=r['step'],r['source_column'];coef=r['residue_integer'][0]
        a,b=max(0,coef),max(0,-coef);value=Fraction(coef,r['residue_denominator'])
        ns=f'JonesRec.Ore.Check.K811.LeadingA0CanonicalSources.Step{step:02}Column{col:02}'
        raw=f'JonesRec.Ore.Check.K811.LeadingA0Source{step:02}Column{col:02}'
        if step==0 and col==0:
            imp=raw+'.ResidueBinding';res=raw+'.ResidueBinding.smallResidue';scale=raw+'.ResidueBinding.u3'
        else:
            imp=raw+'.Data';res=raw+'.Data.smallResidue';scale=raw+'.Data.dl'
        out=['import '+imp,'import JonesRec.Ore.Sys.SignedConstantPolynomial',
            'set_option autoImplicit false','namespace '+ns,'open Polynomial JonesRec.Ore.Native',
            f'def value : ℚ := ({value.numerator} : ℚ) / {value.denominator}',
            f'theorem actual_residue : {res} = C value := by',
            f'  change C ({scale}⁻¹) * (signedNatPoly [{a}] [{b}]).map (Int.castRingHom ℚ) = C value',
            '  rw [constant_scaled_singletons]',
            f'  have h : {scale}⁻¹ * (({a} : ℚ) - ({b} : ℚ)) = value := by decide +kernel',
            '  exact congrArg C h','end '+ns,'#print axioms '+ns+'.actual_residue','']
        p=destination_root/'lean'/Path(*ns.split('.')).with_suffix('.lean')
        if p.exists():
            raise FileExistsError('preserve source')
        p.parent.mkdir(parents=True,exist_ok=True);p.write_text('\n'.join(out))
        modules.append(dict(module=ns,path=str(p),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
            audited_theorems=[ns+'.actual_residue'],semantic_division=False))
    manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1',kernel_checked=False,
        input_pins=[dict(path=str(certificate.resolve()),sha256=hashlib.sha256(certificate.read_bytes()).hexdigest())],
        whole_divisibility=False,whole_minimality=False,modules=modules),indent=2)+'\n')
    return dict(modules=len(modules),kernel_checked=False)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--certificate',type=Path,required=True)
    p.add_argument('--manifest',type=Path,required=True);p.add_argument('--output-root',type=Path);a=p.parse_args()
    print(json.dumps(export(a.certificate,a.manifest,a.output_root)),flush=True)
