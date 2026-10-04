"""Export individual integer source/residue identities; no semantic claims.

The source certificate is untrusted and each requested record gets two L9
signed product checks.  Actual source, orbit, scalar and quotient bindings
must be supplied before invoking LeadingResidue.Holds.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path
from factor_811_two_step_packed_export import split, pack

sys.set_int_max_str_digits(0)


def mul(a, b):
    c = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def produce(certificate, record_index, manifest, output_root=None):
    raw = certificate.read_bytes()
    data = json.loads(raw)
    if data['format'] != 'small-orbit-leading-source-integral-identities/1':
        raise ValueError('unexpected certificate format')
    r = data['records'][record_index]
    bank = data['bank']
    name = f"Leading{bank}{r['orbit_index']}Source{r['step']:02d}Column{r['source_column']:02d}"
    namespace = 'JonesRec.Ore.Check.K811.' + name
    root = Path(__file__).resolve().parents[1] if output_root is None else output_root.resolve()
    dest = root / 'lean' / Path(*namespace.split('.'))
    dest.mkdir(parents=True, exist_ok=True)
    P, v = r['pi_integer'], r['bound']
    pv = [1]
    for _ in range(v):
        pv = mul(pv, P)
    scale = lambda k, x: [k * z for z in x]
    dp, df, da, dl, dr = [r[k + '_denominator'] for k in
                          ['pi', 'source', 'quotient', 'residue', 'remainder']]
    identities = [
        ('Quotient', [scale(dp**v * da, r['source_integer']), [1], [], [1],
                      scale(df, pv), r['quotient_integer']]),
        ('Residue', [scale(dp * dr * dl, r['quotient_integer']), [1],
                     scale(dp * dr * da, r['residue_integer']), [1],
                     scale(da * dl, P), r['remainder_integer']])]
    records = []
    for label, polys in identities:
        values = [s for poly in polys for s in split(poly)]
        ap, am, bp, bm, cp, cm, dp_, dm, ep, em, fp, fm = values
        left = sum(ap)*sum(bp)+sum(am)*sum(bm)+sum(cp)*sum(dm)+sum(cm)*sum(dp_)+sum(ep)*sum(fm)+sum(em)*sum(fp)
        right = sum(ap)*sum(bm)+sum(am)*sum(bp)+sum(cp)*sum(dp_)+sum(cm)*sum(dm)+sum(ep)*sum(fp)+sum(em)*sum(fm)
        base = 1 << max(1, max(left, right).bit_length())
        z = [pack(x, base) for x in values]
        a, b, c, d, e, f, g, h, i, j, k, l = z
        if a*c+b*d+e*h+f*g+i*l+j*k != a*d+b*c+e*g+f*h+i*k+j*l:
            raise ValueError('independent packed replay failed')
        ns = namespace + '.' + label
        names = ['ap','am','bp','bm','cp','cm','dp','dm','ep','em','fp','fm']
        text = ['import JonesRec.Ore.Sys.SignedPackedRelation', 'set_option maxHeartbeats 0',
                'set_option maxRecDepth 100000', 'set_option Elab.async false',
                'namespace ' + ns, 'open JonesRec.Ore.Native']
        text += ['def ' + n + ' : List ℕ := ' + str(x) for n, x in zip(names, values)]
        text += ['theorem relation : signedNatPoly ap am * signedNatPoly bp bm -',
                 '    signedNatPoly cp cm * signedNatPoly dp dm = signedNatPoly ep em * signedNatPoly fp fm := by',
                 '  exact relation_of_packed ' + str(base) + ' ' + ' '.join(names) +
                 ' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
                 'end ' + ns, '#print axioms ' + ns + '.relation', '']
        path = dest / (label + '.lean')
        if path.exists():
            raise FileExistsError('preserve existing source')
        path.write_text('\n'.join(text))
        records.append(dict(module=namespace+'.'+label, path=str(path),
                            source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                            audited_theorems=[ns+'.relation'], semantic_division=False))
    if manifest.exists():
        raise FileExistsError('preserve manifest')
    manifest.write_text(json.dumps(dict(format='actual-two-step-binding-pilot/1',
        kernel_checked=False, semantic_source_binding=False, source_record=record_index,
        certificate_sha256=hashlib.sha256(raw).hexdigest(), modules=records), indent=2)+'\n')
    return dict(modules=len(records), semantic_source_binding=False)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--certificate', type=Path, required=True)
    p.add_argument('--record-index', type=int, required=True)
    p.add_argument('--manifest', type=Path, required=True)
    p.add_argument('--output-root', type=Path, help='private replay root; leaves production sources untouched')
    a = p.parse_args()
    print(json.dumps(produce(a.certificate, a.record_index, a.manifest, a.output_root)), flush=True)
