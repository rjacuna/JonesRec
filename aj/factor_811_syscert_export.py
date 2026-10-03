"""Export actual saved specialized 8_11 class data to the generic Lean checker.

Data export is untrusted. Source-operator, edge, orbit, class completeness and
actual witness matrix bindings remain proof obligations. The scalar hints
contain no inverse: B=[] is intentional because WitSideCheck does not use B.
"""
import argparse
import json
from fractions import Fraction
from pathlib import Path


def lean_int(x):
    if type(x) is not int:
        raise ValueError('integer certificate datum required')
    return str(x) if x >= 0 else '('+str(x)+')'


def rational(x):
    r = Fraction(str(x))
    return '('+str(r.numerator)+' / '+str(r.denominator)+' : ℚ)'


def integer_list(xs):
    return '['+', '.join(lean_int(x) for x in xs)+']'


def edges(es):
    return '['+',\n'.join('{ gamma := '+lean_int(e['gamma'])+
        ', factor := ['+', '.join(rational(x) for x in e['factor'])+
        '], mult := '+lean_int(e['mult'])+' }' for e in es)+']'


def export(cert, target_order, side_class=None):
    if cert['format'] != 'mincert/1' or cert['knot'] != '8_11':
        raise ValueError('8_11 mincert/1 required')
    rec = cert['orders'][str(target_order)]
    if rec['route'] != 'system':
        raise ValueError('system order required')
    if any(any(g for g in c['growth']) for c in rec['classes']):
        raise ValueError('WitSideCheck adapter currently covers zero growth only')
    n = len(cert['common']['cofactor']['R'] if rec['operator']=='R'
            else cert['common']['Ahat_g'])-1
    obs = []
    for ob in rec['local_data']['orbits']:
        obs.append('{ can := ['+', '.join(rational(x) for x in ob['canonical'])+
                   '], a := '+lean_int(ob['window'][0])+', b := '+lean_int(ob['window'][1])+
                   ', pts := ['+', '.join('('+', '.join(lean_int(x) for x in point)+')'
                       for point in ob['points_j_ordp0_ordpn'])+'], unimodular := '+
                   str(ob['unimodular']).lower()+' }')
    cls = ['{ growth := '+integer_list(c['growth'])+', S0 := '+
           integer_list(c['S0_multiplicities'])+', d := '+lean_int(c['d'])+' }'
           for c in rec['classes']]
    body = ['import JonesRec.Ore.Sys.SystemPacked', 'import JonesRec.Ore.Check.K811.Factor', 'import JonesRec.Ore.Sys.Dec', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000',
        '/-! Untrusted specialized class data; no source binding or minimality claim. -/',
        'namespace JonesRec.Ore.Sys.K811Q2Order'+str(target_order),
        'def c : SysCert := { g := '+str(cert['g'])+', n := '+str(n)+', k := '+str(rec['k'])+
        ', roots0 := '+edges(rec['local_data']['roots0'])+', rootsoo := '+
        edges(rec['local_data']['rootsoo'])+', orbits := ['+',\n'.join(obs)+
        '], classes := ['+',\n'.join(cls)+'] }']
    for i, cl in enumerate(rec['classes']):
        if cl['excluded_by'] != 'rank witness':
            raise ValueError('class is not a full-rank exclusion')
        w = cl['witness']
        if w['rank'] != w['m'] or w['d'] != cl['d']:
            raise ValueError('inconsistent stored witness hint')
        phi = Fraction(cl['phi0']) * Fraction(cert['g'])**(-cl['mu_tropical'])
        body.append('def w'+str(i)+' : WitHint := { t0 := '+integer_list(cl['S0_multiplicities'])+
            ', d := '+str(cl['d'])+', phi := '+rational(phi)+', gam := '+lean_int(cl['gamma0'])+
            ', p := '+str(w['p'])+', x0 := '+str(w['x0'])+', B := [] }')
    body.append('noncomputable def sourceRows : ℕ → List ℤ := JonesRec.Ore.Check.K811.'+('Rl' if rec['operator']=='R' else 'A2'))
    body.append('theorem edge_ok : c.EdgeOK := by unfold SysCert.EdgeOK; decide +kernel')
    body.append('theorem canonical_ok : c.CanOK := by unfold SysCert.CanOK; decide +kernel')
    if side_class is not None:
        if not 0 <= side_class < len(rec['classes']):
            raise ValueError('class index outside saved universe')
        wi='w'+str(side_class)
        predicates=[f'c.dcl (List.replicate c.orbits.length 0) {wi}.t0 = {wi}.d',
            f'c.classConst {wi}.t0 = {wi}.phi',f'gammaOf c.roots0 {wi}.t0 = {wi}.gam',
            f'2 < {wi}.p', f'{wi}.p < 2 ^ 64',f'(({wi}.x0 : ℕ) : ZMod {wi}.p) ≠ 0',
            f'((c.g : ℤ) : ZMod {wi}.p) ≠ 0',
            f'∀ y ∈ ptsL ((c.g : ℤ) : ZMod {wi}.p) ((c.g : ℤ) : ZMod {wi}.p) {wi}.d, y ≠ 1']
        for j,predicate in enumerate(predicates):
            body.append(f'theorem side_{side_class}_{j} : {predicate} := by decide +kernel')
            body.append(f'#print axioms side_{side_class}_{j}')
        w=rec['classes'][side_class]['witness']
        points=[(w['x0']*pow(cert['g'],j,w['p']))%w['p'] for j in range(w['d']+1)]
        def point_pred(y):
            return f'JonesRec.Ore.DCurv.hornerZ (sourceRows c.n) {y} ≠ 0 ∧ {wi}.numv {y} ≠ 0 ∧ DvOf {wi}.p c.g c.orbits (List.replicate c.orbits.length 0) {y} ≠ 0'
        for j,y in enumerate(points):
            body.append(f'theorem point_{side_class}_{j} : '+point_pred(f'({y} : ZMod {wi}.p)')+' := by\n  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel')
        point_list='['+', '.join(str(y) for y in points)+']'
        body.append(f'theorem point_list_{side_class} : ptsL ((c.g : ℤ) : ZMod {wi}.p) (({wi}.x0 : ℕ) : ZMod {wi}.p) ({wi}.d + 1) = ({point_list} : List (ZMod {wi}.p)) := by decide +kernel')
        body.append(f'theorem side_{side_class}_8 : ∀ y ∈ ptsL ((c.g : ℤ) : ZMod {wi}.p) (({wi}.x0 : ℕ) : ZMod {wi}.p) ({wi}.d + 1), '+point_pred('y')+f' := by\n  rw [point_list_{side_class}]\n  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]\n  exact ⟨'+', '.join(f'point_{side_class}_{j}' for j in range(len(points)))+'⟩')
        body.append(f'theorem side_check_{side_class} : WitSideCheck c sourceRows {wi} := by\n  unfold WitSideCheck\n  exact ⟨'+', '.join(f'side_{side_class}_{j}' for j in range(9))+'⟩')
        body.append('#print axioms side_check_'+str(side_class))
    body.append('end JonesRec.Ore.Sys.K811Q2Order'+str(target_order))
    return '\n'.join(body)+'\n'


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--certificate', default='out/mincert/8_11_g2_system.json')
    ap.add_argument('--order', type=int, choices=[1,2,3,11,12], required=True)
    ap.add_argument('--output', required=True)
    ap.add_argument('--side-class', type=int)
    args = ap.parse_args()
    cert = json.loads(Path(args.certificate).read_text())
    Path(args.output).write_text(export(cert,args.order,args.side_class))
