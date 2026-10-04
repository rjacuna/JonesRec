"""Emit bounded signed scalar aliases for an individual leading-source record."""
import argparse
import json
import sys
from pathlib import Path
from factor_811_two_step_packed_export import split

sys.set_int_max_str_digits(0)


def produce(certificate, index, output):
    r = json.loads(certificate.read_text())['records'][index]
    if (index, r['orbit_index'], r['step'], r['source_column'],
        r['bound'], r['quotient_denominator']) != (0, 0, 0, 0, 1, 1):
        raise ValueError('bounded first actual-source pilot only')
    if output.exists():
        raise FileExistsError('preserve prior source')
    dp, da, dl, dr = [r[k+'_denominator'] for k in ['pi','quotient','residue','remainder']]
    ns = 'JonesRec.Ore.Check.K811.LeadingA0Source00Column00.ResidueAliases'
    base = 'JonesRec.Ore.Check.K811.LeadingA0Source00Column00'
    lp, lm = split(r['residue_integer'])
    lines = ['import '+base+'.Quotient', 'import '+base+'.Residue',
             'import JonesRec.Ore.Sys.SignedScaledSourceBinding',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000',
             'set_option Elab.async false', 'namespace '+ns,
             'open Polynomial JonesRec.Ore.Native',
             'def lp : List ℕ := '+str(lp), 'def lm : List ℕ := '+str(lm)]
    aliases = [('quotient_alias', 'Residue.ap', 'Residue.am', 'Quotient.fp', 'Quotient.fm', dp*dr*dl, len(r['quotient_integer'])),
               ('residue_alias', 'Residue.cp', 'Residue.cm', 'lp', 'lm', dp*dr*da, len(r['residue_integer'])),
               ('point_alias', 'Residue.ep', 'Residue.em', 'Quotient.ep', 'Quotient.em', da*dl, len(r['pi_integer']))]
    for name, ap, am, bp, bm, scalar, length in aliases:
        lines += ['def '+name+'Scalar : ℤ := '+str(scalar),
                  'theorem '+name+' : signedNatPoly '+ap+' '+am+' =',
                  '    C '+name+'Scalar * signedNatPoly '+bp+' '+bm+' := by',
                  '  have h : ∀ i : Fin '+str(length)+', ('+ap+'.getD i.val 0 : ℤ) - ('+am+'.getD i.val 0 : ℤ) =',
                  '      '+name+'Scalar * (('+bp+'.getD i.val 0 : ℤ) - ('+bm+'.getD i.val 0 : ℤ)) := by decide +kernel',
                  '  apply signedNatPoly_eq_scaled_signed',
                  '  intro i hi',
                  '  exact h ⟨i, by change i < '+str(length)+' at hi; exact hi⟩']
    lines += ['end '+ns]+['#print axioms '+ns+'.'+a[0] for a in aliases]+['']
    output.write_text('\n'.join(lines))
    return dict(theorems=len(aliases), output=str(output), kernel_checked=False)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--certificate', type=Path, required=True)
    p.add_argument('--record-index', type=int, required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    print(json.dumps(produce(a.certificate, a.record_index, a.output)), flush=True)
