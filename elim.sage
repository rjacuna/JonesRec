#!/usr/bin/env sage
"""Staged elimination for Brown–Jordan's localised quantum A-ideal.

    sage elim.sage out/KNOT.json [--order Y2,Y1] [--gf P Q0] [--no-final]

Reads the G-algebra exported by bj_export.sage, then repeats: eliminate one
skeletal variable Y_j (with its inverse) by a Plural elimination ideal, drop it
from the algebra, and specialise every thread monodromy r_i that has become
central (it q-commutes only with Y's).  At the end the inverses of M and L are
eliminated, leaving a left ideal in C_q[M, L].  Coefficients live in Q(qrt2),
qrt2 = q^{1/2}, or in GF(P) with qrt2 = Q0 when --gf is given.
"""
import sys, json, time, itertools
from sage.all import *

args = sys.argv[1:]
path = args[0]
order = None; gf = None; final = True
i = 1
while i < len(args):
    if args[i] == '--order': order = args[i+1].split(','); i += 2
    elif args[i] == '--gf': gf = (int(args[i+1]), int(args[i+2])); i += 3
    elif args[i] == '--no-final': final = False; i += 1
    else: i += 1

D = json.load(open(path))
if gf is None:
    S = PolynomialRing(QQ, 'qrt2').fraction_field(); qrt2 = S.gen()
    def coeff(s):
        return S(sage_eval(s, locals={'qrt2': qrt2}))
else:
    p, q0 = gf
    S = GF(p); Sq = PolynomialRing(GF(p), 'qrt2').fraction_field(); tq = Sq.gen()
    def coeff(s):
        v = Sq(sage_eval(s, locals={'qrt2': tq}))
        return v.numerator()(q0) / v.denominator()(q0)

qrel = {}   # (g1, g2) -> coefficient c with g1*g2 = c * g2*g1, g1 later than g2 in the order
for r in D['relations']:
    qrel[(r['g1'], r['g2'])] = coeff(r['coeff'])

def build(gens):
    """The G-algebra on these generators (a sub-list of D['gens'], in the same order)."""
    F = FreeAlgebra(S, len(gens), gens)
    fg = dict(zip(gens, F.gens()))
    rels = {}
    for a, b in itertools.combinations(gens, 2):        # a before b
        c = qrel.get((b, a))
        if c is not None and c != 1:
            rels[fg[b] * fg[a]] = c * fg[a] * fg[b]
    A = F.g_algebra(rels)
    return A, dict(zip(gens, A.gens()))

def elem(A, ag, gens, terms):
    """A Plural element from exported terms (normal-ordered monomials)."""
    tot = A.zero()
    for t in terms:
        m = A(coeff(t['coeff']))
        for g in gens:                                  # generator order = normal order
            e = t['mono'].get(g, 0)
            if e:
                m = m * ag[g] ** e
        tot += m
    return tot

def to_terms(A, gens, x):
    out = []
    for e, c in x.dict().items():
        out.append({'coeff': str(c), 'mono': {gens[i]: int(e[i]) for i in range(len(gens)) if e[i]}})
    return out

def reparse(A, ag, gens, terms_list):
    """Terms produced by to_terms in the old algebra, read into the new one (string coefficients)."""
    tot_list = []
    for terms in terms_list:
        tot = A.zero()
        for t in terms:
            m = A(coeff(t['coeff'])) if gf is None else A(S(t['coeff']))
            for g in gens:
                e = t['mono'].get(g, 0)
                if e:
                    m = m * ag[g] ** e
            tot += m
        if tot != 0:
            tot_list.append(tot)
    return tot_list

gens = list(D['gens'])
A, ag = build(gens)
ideal_gens = [elem(A, ag, gens, t) for t in D['inverse_relations'] + D['bulk']]
# thread values: element c*mono = 1  =>  mono = 1/c.  Single-generator relations give
# scalar values for r_i (or ri_i); several relations may hit the same generator with
# different q-powers (the paired thread monodromies of Lemma 4.5 are identified in the
# quotient lattice without their q-shift): --threads last reproduces the authors' code
# (a dict, last assignment wins), --threads first keeps the first.  Multi-generator
# relations are reported as consistency checks.
policy = 'last'
if '--threads' in args: policy = args[args.index('--threads') + 1]
thread_val = {}; checks = []
for t in D['threads']:
    assert len(t) == 1
    mono = t[0]['mono']; c = coeff(t[0]['coeff'])
    if len(mono) == 1:
        (g, e), = mono.items()
        if g.startswith('ri'):
            name = 'r' + g[2:]; val = c ** (1 / e) if e == 1 else None
            val = c if e == 1 else None
        else:
            name = g; val = (1 / c) if e == 1 else None
        if val is None:
            checks.append((mono, 1 / c)); continue
        if name in thread_val and thread_val[name] != val:
            print("  note: %s gets %s and %s (ratio %s); policy %s" % (name, thread_val[name], val, val / thread_val[name], policy))
            if policy == 'first': continue
        thread_val[name] = val
    else:
        checks.append((mono, 1 / c))
for mono, target in checks:
    v = S(1)
    ok = True
    for g, e in mono.items():
        name = 'r' + g[2:] if g.startswith('ri') else g
        if name not in thread_val: ok = False; break
        v *= thread_val[name] ** (-e if g.startswith('ri') else e)
    print("  thread check %s = %s: %s" % (mono, target, ("holds" if v == target else "FAILS (value %s)" % v) if ok else "unresolved"))
skeletal = [g for g in D['skeletal'] if not g.startswith('Yi')]
if order: skeletal = order
print("knot %s: %d tetrahedra, generators %s" % (D['knot'], D['num_tet'], gens))
print("thread values:", {k: str(v) for k, v in thread_val.items()})

def specialise_central_threads(gens, ideal_terms):
    """Substitute every r_i that commutes with all remaining generators; return new gens, terms."""
    changed = True
    while changed:
        changed = False
        for name, val in thread_val.items():
            inv = 'ri' + name[1:]
            if name not in gens: continue
            others = [g for g in gens if g not in (name, inv)]
            central = all(qrel.get((name, g), 1) == 1 and qrel.get((g, name), 1) == 1 for g in others)
            if not central: continue
            new_terms = []
            for terms in ideal_terms:
                nt = []
                for t in terms:
                    e = t['mono'].get(name, 0); ei = t['mono'].get(inv, 0)
                    cval = (coeff(t['coeff']) if gf is None else S(t['coeff'])) * val ** (e - ei)
                    mono = {g: x for g, x in t['mono'].items() if g not in (name, inv)}
                    nt.append({'coeff': str(cval), 'mono': mono})
                new_terms.append(nt)
            ideal_terms = new_terms
            gens = others
            changed = True
            print("  specialised %s -> %s; %d generators left" % (name, val, len(gens)))
    return gens, ideal_terms

t0 = time.time()
current_terms = [to_terms(A, gens, x) for x in ideal_gens]
for Y in skeletal:
    Yi = 'Yi' + Y[1:]
    A, ag = build(gens)
    I = A.ideal(reparse(A, ag, gens, current_terms))
    t1 = time.time()
    J = I.elimination_ideal([ag[Y], ag[Yi]])
    print("eliminated %s: %d -> %d generators of the ideal, %.1f s" % (Y, I.ngens(), J.ngens(), time.time() - t1))
    gens = [g for g in gens if g not in (Y, Yi)]
    current_terms = [to_terms(J.ring(), list(D['gens']) if False else [str(g) for g in J.ring().gens()], x) for x in J.gens()]
    # J lives in the old algebra; its generators do not involve Y, Yi, so the terms parse in the smaller one
    gens, current_terms = specialise_central_threads(gens, current_terms)
# leftover threads (should be none): specialise anyway
gens, current_terms = specialise_central_threads(gens, current_terms)
A, ag = build(gens)
I = A.ideal(reparse(A, ag, gens, current_terms))
if final:
    t1 = time.time()
    J = I.elimination_ideal([ag[g] for g in gens if g in ('Mi', 'Li') or g.startswith('ri')])
    print("eliminated inverses: %d generators, %.1f s; total %.1f s" % (J.ngens(), time.time() - t1, time.time() - t0))
    print("QUANTUM A-IDEAL (left ideal in C_q[M,L], qrt2 = q^(1/2)):")
    for g in J.gens():
        print("  ", g)
    if gf is None:
        R = PolynomialRing(QQ, 'M,L'); Mv, Lv = R.gens()
        try:
            refA = R(sage_eval(D['ref_A'].replace('^', '**'), locals={'M': Mv, 'L': Lv}))
        except Exception as ex:
            refA = None; print("  (could not parse reference A:", D['ref_A'][:80], ")")
        for g in J.gens():
            for s in (-1, 1):
                gq = R(0)
                for e, c in g.dict().items():
                    cv = QQ(c.numerator()(s) / c.denominator()(s))
                    gq += cv * Mv ** e[0] * Lv ** e[2] if len(e) >= 3 else 0
                print("   q^(1/2) = %2d: %s" % (s, factor(gq) if gq != 0 else 0),
                      "| divisible by A_K" if refA is not None and gq != 0 and refA.divides(gq) else "")
else:
    print("ideal before the final elimination: %d generators in %s" % (I.ngens(), gens))
