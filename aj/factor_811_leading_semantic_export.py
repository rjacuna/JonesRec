"""Bind bounded leading-source certificates to actual A2/Rl and orbit data.

Every emitted source/substitution, polynomial power, denominator alias and
orbit point is kernel checked.  No certificate metadata is an assumption.
This exporter supplies source Holds leaves, not matrix windows or DivsOK.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path
from factor_811_leading_source_packed_export import produce as arithmetic, mul
from factor_811_two_step_packed_export import split

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[1]


def export(certificate, indices, manifest, output_root=None):
    data = json.loads(certificate.read_text())
    if data['format'] != 'small-orbit-leading-source-integral-identities/1':
        raise ValueError('unexpected certificate format')
    bank = data['bank']
    if bank not in ('A', 'R'):
        raise ValueError('unknown source bank')
    hints = json.loads((ROOT / f'out/mincert/8_11_{bank}_two_step_div_hints.json').read_text())
    root = ROOT if output_root is None else output_root.resolve()
    modules = []
    record_manifests = []
    indices = list(range(len(data['records']))) if indices is None else indices
    if len(indices) != len(set(indices)):
        raise ValueError('duplicate record indices')
    if manifest.exists():
        raise FileExistsError('preserve prior manifest')
    for local_index in indices:
        record_start = len(modules)
        r = data['records'][local_index]
        if r['source_denominator'] != 1:
            raise ValueError('actual integer source bank required')
        ci, step, oi, v = [r[k] for k in ['source_column', 'step', 'orbit_index', 'bound']]
        if not (0 <= ci < len(hints['actual_source_rows']) and 0 <= oi < 3 and step >= 0):
            raise ValueError('invalid actual source/orbit indices')
        original = data.get('parent_record_indices', list(range(len(data['records']))))[local_index]
        descriptor = f'Leading{bank}{oi}Source{step:02d}Column{ci:02d}'
        ns = 'JonesRec.Ore.Check.K811.' + descriptor
        dest = root / 'lean' / Path(*ns.split('.'))
        arith_manifest = manifest.with_name(manifest.stem + f'.record{original}.arithmetic.json')
        arithmetic(certificate, local_index, arith_manifest, root)
        modules.extend(json.loads(arith_manifest.read_text())['modules'])
        dp, da, dl, dr = [r[k+'_denominator'] for k in ['pi','quotient','residue','remainder']]
        if min(dp, da, dl, dr) <= 0:
            raise ValueError('nonpositive denominator')
        pv = [1]
        for _ in range(v):
            pv = mul(pv, r['pi_integer'])
        pp, pm = split(r['pi_integer'])
        lp, lm = split(r['residue_integer'])
        source = f'JonesRec.Ore.Check.K811.{"A2" if bank == "A" else "Rl"} {ci}'
        orbits = 'JonesRec.Ore.Check.K811N.orbs' + bank
        size = max(len(r['source_integer']), len(hints['actual_source_rows'][ci]))
        aqsize, leadsize, psize = len(r['quotient_integer']), len(r['residue_integer']), len(r['pi_integer'])
        power_size = len(pv)
        prefix = ['set_option maxHeartbeats 0', 'set_option maxRecDepth 100000',
                  'set_option Elab.async false', 'set_option autoImplicit false']

        def save(label, imports, body, audits):
            path = dest / (label + '.lean')
            if path.exists():
                raise FileExistsError('preserve checked source ' + str(path))
            content = ['import '+i for i in imports] + prefix + ['namespace '+ns+'.'+label,
                'open Polynomial JonesRec.Ore.Native JonesRec.Ore.DCurv JonesRec.Ore.Sys']
            content += body + ['end '+ns+'.'+label]
            content += ['#print axioms '+ns+'.'+label+'.'+a for a in audits] + ['']
            path.write_text('\n'.join(content))
            modules.append(dict(module=ns+'.'+label, path=str(path),
                source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                audited_theorems=[ns+'.'+label+'.'+a for a in audits], semantic_division=False))

        save('Data', [ns+'.Quotient', ns+'.Residue',
            'JonesRec.Ore.Check.K811.Factor', 'JonesRec.Ore.Check.K811.RData',
            'JonesRec.Ore.Check.K811N.Orbits', 'JonesRec.Ore.Native.PolyMod',
            'JonesRec.Ore.Sys.SignedSourceBinding'], [
            'def piInteger : List ℤ := '+str(r['pi_integer']),
            'def powerInteger : List ℤ := '+str(pv),
            'def pp : List ℕ := '+str(pp), 'def pm : List ℕ := '+str(pm),
            'def lp : List ℕ := '+str(lp), 'def lm : List ℕ := '+str(lm),
            'def sourceScale : ℤ := '+str(dp**v*da),
            'def residueAScale : ℤ := '+str(dp*dr*dl),
            'def residueLScale : ℤ := '+str(dp*dr*da),
            'def residuePScale : ℤ := '+str(da*dl),
            'def dp : ℚ := '+str(dp), 'def da : ℚ := '+str(da),
            'def dl : ℚ := '+str(dl), 'def dr : ℚ := '+str(dr),
            'abbrev orbitIndex : Fin '+orbits+'.length := ⟨'+str(oi)+', by decide +kernel⟩',
            'noncomputable def P : ℚ[X] := (polyOfList piInteger).map (Int.castRingHom ℚ)',
            'noncomputable def A : ℚ[X] := (signedNatPoly Quotient.fp Quotient.fm).map (Int.castRingHom ℚ)',
            'noncomputable def L : ℚ[X] := (signedNatPoly lp lm).map (Int.castRingHom ℚ)',
            'noncomputable def R : ℚ[X] := (signedNatPoly Residue.fp Residue.fm).map (Int.castRingHom ℚ)',
            'noncomputable def F : ℚ[X] := ((polyOfList ('+source+')).comp (C (2 ^ '+str(step)+' : ℤ) * X)).map (Int.castRingHom ℚ)',
            'noncomputable def divisor : ℚ[X] := ptPoly (2 : ℚ) (canOf '+orbits+' orbitIndex) (aOf '+orbits+' orbitIndex)',
            'noncomputable def smallResidue : ℚ[X] := C (dl⁻¹) * L',
            'theorem point_numerator : signedNatPoly pp pm = polyOfList piInteger := by',
            '  have h : ∀ i : Fin '+str(psize)+', (pp.getD i.val 0 : ℤ) - (pm.getD i.val 0 : ℤ) = piInteger.getD i.val 0 := by decide +kernel',
            '  apply signedNatPoly_eq_source', '  intro i hi',
            '  exact h ⟨i, by change i < '+str(psize)+' at hi; exact hi⟩'], ['point_numerator'])

        save('SourceBinding', [ns+'.Data', 'JonesRec.Ore.Sys.SignedShiftedSourceBinding'], [
            'theorem actual_source_scaled : signedNatPoly Quotient.ap Quotient.am =',
            '    C Data.sourceScale * (polyOfList ('+source+')).comp (C (2 ^ '+str(step)+' : ℤ) * X) := by',
            '  have h : ∀ i : Fin '+str(size)+', (Quotient.ap.getD i.val 0 : ℤ) - (Quotient.am.getD i.val 0 : ℤ) =',
            '      Data.sourceScale * (('+source+').getD i.val 0 * (2 ^ '+str(step)+' : ℤ) ^ i.val) := by decide +kernel',
            '  apply signedNatPoly_eq_scaled_shifted_source', '  intro i hi',
            '  exact h ⟨i, by change i < '+str(size)+' at hi; exact hi⟩',
            'theorem mapped_source : (signedNatPoly Quotient.ap Quotient.am).map (Int.castRingHom ℚ) =',
            '    C (Data.dp ^ '+str(v)+' * Data.da) * Data.F := by',
            '  rw [actual_source_scaled, Polynomial.map_mul, Polynomial.map_C]',
            '  change C (Data.sourceScale : ℚ) * Data.F = _',
            '  have hs : (Data.sourceScale : ℚ) = Data.dp ^ '+str(v)+' * Data.da := by norm_num [Data.sourceScale, Data.dp, Data.da]',
            '  rw [hs]'], ['actual_source_scaled','mapped_source'])

        save('PowerBinding', [ns+'.Data', 'JonesRec.Ore.Sys.SignedPolynomialPowers'], [
            'theorem power_list : ppowL Data.piInteger '+str(v)+' = Data.powerInteger := by decide +kernel',
            'theorem power_binding : signedNatPoly Quotient.ep Quotient.em = (polyOfList Data.piInteger) ^ '+str(v)+' := by',
            '  have h : ∀ i : Fin '+str(power_size)+', (Quotient.ep.getD i.val 0 : ℤ) - (Quotient.em.getD i.val 0 : ℤ) = Data.powerInteger.getD i.val 0 := by decide +kernel',
            '  apply signedNatPoly_eq_power_source _ _ _ _ _ power_list', '  intro i hi',
            '  exact h ⟨i, by change i < '+str(power_size)+' at hi; exact hi⟩',
            'theorem mapped_power : (signedNatPoly Quotient.ep Quotient.em).map (Int.castRingHom ℚ) = Data.P ^ '+str(v)+' := by',
            '  rw [power_binding, Polynomial.map_pow]', '  rfl'], ['power_list','power_binding','mapped_power'])

        aliases = [('quotient_alias','Residue.ap','Residue.am','Quotient.fp','Quotient.fm','Data.residueAScale',aqsize),
                   ('residue_alias','Residue.cp','Residue.cm','Data.lp','Data.lm','Data.residueLScale',leadsize),
                   ('point_alias','Residue.ep','Residue.em','Data.pp','Data.pm','Data.residuePScale',psize)]
        body=[]
        for name, ap, am, bp, bm, scalar, length in aliases:
            body += ['theorem '+name+' : signedNatPoly '+ap+' '+am+' = C '+scalar+' * signedNatPoly '+bp+' '+bm+' := by',
                     '  have h : ∀ i : Fin '+str(length)+', ('+ap+'.getD i.val 0 : ℤ) - ('+am+'.getD i.val 0 : ℤ) =',
                     '      '+scalar+' * (('+bp+'.getD i.val 0 : ℤ) - ('+bm+'.getD i.val 0 : ℤ)) := by decide +kernel',
                     '  apply signedNatPoly_eq_scaled_signed', '  intro i hi',
                     '  exact h ⟨i, by change i < '+str(length)+' at hi; exact hi⟩']
        for name, lhs, scalar, target in [
                ('mapped_quotient','Residue.ap Residue.am','Data.dp * Data.dr * Data.dl','Data.A'),
                ('mapped_residue','Residue.cp Residue.cm','Data.dp * Data.dr * Data.da','Data.L'),
                ('mapped_point','Residue.ep Residue.em','Data.da * Data.dl','Data.P')]:
            alias = {'mapped_quotient':'quotient_alias','mapped_residue':'residue_alias','mapped_point':'point_alias'}[name]
            unit = {'mapped_quotient':'Data.residueAScale','mapped_residue':'Data.residueLScale','mapped_point':'Data.residuePScale'}[name]
            body += ['theorem '+name+' : (signedNatPoly '+lhs+').map (Int.castRingHom ℚ) = C ('+scalar+') * '+target+' := by',
                     '  rw ['+alias+', Polynomial.map_mul, Polynomial.map_C]']
            if name=='mapped_point':
                body += ['  rw [Data.point_numerator]']
            body += ['  change C ('+unit+' : ℚ) * '+target+' = _',
                     '  have hs : ('+unit+' : ℚ) = '+scalar+' := by norm_num ['+unit+', Data.dp, Data.da, Data.dl, Data.dr]',
                     '  rw [hs]']
        save('ResidueAliases', [ns+'.Data','JonesRec.Ore.Sys.SignedScaledSourceBinding'], body,
             [a[0] for a in aliases]+['mapped_quotient','mapped_residue','mapped_point'])

        save('PointBinding', [ns+'.Data','JonesRec.Ore.Sys.CertBridge'], [
            'theorem point_binding : C (Data.dp⁻¹) * Data.P = Data.divisor := by',
            '  have hp : polyL (ptPolyL 2 ('+orbits+'.get Data.orbitIndex).can ('+orbits+'.get Data.orbitIndex).a) = Data.divisor := by',
            '    rw [polyL_ptPolyL (by norm_num), pointPoly_eq_ptPoly 2 (by decide +kernel)]',
            '    norm_num [Data.divisor, canOf, aOf]',
            '  have hl : ptPolyL 2 ('+orbits+'.get Data.orbitIndex).can ('+orbits+'.get Data.orbitIndex).a =',
            '      Data.piInteger.map (fun z => Data.dp⁻¹ * (z : ℚ)) := by decide +kernel',
            '  rw [hl] at hp',
            '  have hm : Data.piInteger.map (fun z => Data.dp⁻¹ * (z : ℚ)) =',
            '      (Data.piInteger.map (Int.cast : ℤ → ℚ)).map (Data.dp⁻¹ * ·) := by decide +kernel',
            '  rw [hm, polyL_map_mul, polyL_map_intCast\'] at hp',
            '  exact hp'], ['point_binding'])

        save('Actual', [ns+'.SourceBinding',ns+'.PowerBinding',ns+'.ResidueAliases',ns+'.PointBinding',
                       'JonesRec.Ore.Sys.LeadingResidueCleared'], [
            'theorem cleared_quotient_identity : C (Data.dp ^ '+str(v)+' * Data.da) * Data.F = Data.P ^ '+str(v)+' * Data.A := by',
            '  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) Quotient.relation',
            '  simp only [Polynomial.map_sub, Polynomial.map_mul] at h',
            '  have hb : (signedNatPoly Quotient.bp Quotient.bm).map (Int.castRingHom ℚ) = 1 := by simp [Quotient.bp, Quotient.bm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]',
            '  have hc : (signedNatPoly Quotient.cp Quotient.cm).map (Int.castRingHom ℚ) = 0 := by simp [Quotient.cp, Quotient.cm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]',
            '  rw [SourceBinding.mapped_source, PowerBinding.mapped_power, hb, hc] at h',
            '  simpa only [mul_one, zero_mul, sub_zero, Data.A] using h',
            'theorem cleared_residue_identity : C (Data.dp * Data.dr) * (C Data.dl * Data.A - C Data.da * Data.L) = C (Data.da * Data.dl) * Data.P * Data.R := by',
            '  have h := congrArg (fun f : ℤ[X] => f.map (Int.castRingHom ℚ)) Residue.relation',
            '  simp only [Polynomial.map_sub, Polynomial.map_mul] at h',
            '  have hb : (signedNatPoly Residue.bp Residue.bm).map (Int.castRingHom ℚ) = 1 := by simp [Residue.bp, Residue.bm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]',
            '  have hd : (signedNatPoly Residue.dp Residue.dm).map (Int.castRingHom ℚ) = 1 := by simp [Residue.dp, Residue.dm, signedNatPoly, liftedNatPoly, JonesRec.Ore.PackedNat.poly]',
            '  rw [ResidueAliases.mapped_quotient, ResidueAliases.mapped_residue, ResidueAliases.mapped_point, hb, hd] at h',
            '  simp only [mul_one] at h',
            '  calc',
            '    _ = C (Data.dp * Data.dr * Data.dl) * Data.A - C (Data.dp * Data.dr * Data.da) * Data.L := by simp only [C_mul]; ring',
            '    _ = _ := h',
            'theorem actual_source_holds : LeadingResidue.Holds Data.divisor '+str(v)+' Data.F Data.smallResidue := by',
            '  have h := LeadingResidue.holds_of_cleared_identities Data.dp Data.da Data.dl Data.dr '+str(v)+' Data.F Data.P Data.A Data.L Data.R',
            '    (by norm_num [Data.dp]) (by norm_num [Data.da]) (by norm_num [Data.dl]) (by norm_num [Data.dr])',
            '    cleared_quotient_identity cleared_residue_identity',
            '  simpa only [PointBinding.point_binding, Data.smallResidue] using h'],
             ['cleared_quotient_identity','cleared_residue_identity','actual_source_holds'])
        record_manifest = manifest.with_name(manifest.stem + f'.record{original}.bindings.json')
        if record_manifest.exists():
            raise FileExistsError('preserve record manifest')
        record_manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1',
            kernel_checked=False, original_record_index=original,
            input_certificate_sha256=hashlib.sha256(certificate.read_bytes()).hexdigest(),
            whole_divisibility=False, whole_minimality=False,
            modules=modules[record_start:]),indent=2)+'\n')
        record_manifests.append(dict(path=str(record_manifest.resolve()),
            sha256=hashlib.sha256(record_manifest.read_bytes()).hexdigest(),
            original_record_index=original))
    manifest.write_text(json.dumps(dict(format='actual-leading-source-semantic-family/1',kernel_checked=False,
        input_certificate_sha256=hashlib.sha256(certificate.read_bytes()).hexdigest(),
        source_records=indices, whole_divisibility=False, whole_minimality=False,
        record_manifests=record_manifests, modules=modules),indent=2)+'\n')
    return dict(modules=len(modules), source_records=len(indices), kernel_checked=False)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--certificate',type=Path,required=True)
    p.add_argument('--record-index',type=int,action='append')
    p.add_argument('--manifest',type=Path,required=True)
    p.add_argument('--output-root',type=Path)
    a=p.parse_args()
    print(json.dumps(export(a.certificate,a.record_index,a.manifest,a.output_root)),flush=True)
