"""Original first-k2 rational guards, valid also at the first endpoint.

Do not assert nonvanishing of the retained raw preproduct guards. In
particular no N²-X1 premise is added to the rational scalar law.
"""
import hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj/bench'))
from sage.all import PolynomialRing,QQ
from certificate_811_first_k2_scalar import SOURCE,SOURCE_SHA,INDICES,NAMESPACE
from certificate_811_lean_quotient import balanced,degree

OUTPUT=ROOT/'lean/JonesRec/Holonomic/FirstK2ScalarGuards811.lean'


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SOURCE_SHA:raise ValueError('Original scalar ledger changed')
    source=json.loads(raw)
    P=PolynomialRing(QQ,['v','N','X1','X2','X3']);v,N,X,Y,Z=P.gens()
    named={'v':v,'N':N,'Y':Y,'X':X,'S':v**2-1,'C':v**6*N**4-1,
           'R1':v**2*X-1,'H1':v**4*N**2*X-1,'R2':v**2*Y-1,
           'H2':v**4*N**2*Y-1,'I2':N**2-Y}
    expressions={'v':'(.var 0)','N':'(.var 1)','Y':'(.var 2)','X':'(.var 3)',
        'S':'(.add (.pow (.var 0) 2) (.int (-1)))',
        'C':'(.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.int (-1)))',
        'R1':'(.add (.mul (.pow (.var 0) 2) (.var 3)) (.int (-1)))',
        'H1':'(.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.var 3)) (.int (-1)))',
        'R2':'(.add (.mul (.pow (.var 0) 2) (.var 2)) (.int (-1)))',
        'H2':'(.add (.mul (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.var 2)) (.int (-1)))',
        'I2':'(.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2)))'}
    values={'v':'v','N':'N','Y':'Y','X':'X','S':'v^2-1','C':'v^6*N^4-1',
            'R1':'v^2*X-1','H1':'v^4*N^2*X-1','R2':'v^2*Y-1','H2':'v^4*N^2*Y-1','I2':'N^2-Y'}
    def decode(raw):return P({tuple(e):QQ(a)/QQ(b) for e,a,b in raw})
    def factor(raw):
        rest=decode(raw); factors=[]
        if not rest:raise ValueError('Original rational guard is zero')
        for name,q in named.items():
            m=0
            while True:
                quotient,remainder=rest.quo_rem(q)
                if remainder:break
                rest=quotient;m+=1
            if m:factors.append((name,m))
        if not rest.is_constant() or rest not in [P(1),P(-1)]:
            raise ValueError(('Unlisted original rational guard factor',rest))
        return int(rest.constant_coefficient()),factors
    def products(parts,proofs):
        if len(parts)==1:return parts[0],proofs[0]
        middle=len(parts)//2
        a,ha=products(parts[:middle],proofs[:middle]);b,hb=products(parts[middle:],proofs[middle:])
        return '('+a+'*'+b+')','(mul_ne_zero '+ha+' '+hb+')'
    lines=['import JonesRec.QSeries.RacahNewtonGeneric']
    for index in INDICES:
        item=source['identities'][index];label=item['direction']+'_C'+str(item['component'])
        lines.append('import JonesRec.Ore.Check.Ann.A811FirstK2Scalar.'+label)
    lines += ['', '/-! Original unspecialized scalar term/common guards at the actual first endpoint.',
              'No I1=N²-X1 premise is used. Raw preproduct guards stay separate.',
              'Original source SHA256: '+SOURCE_SHA+' -/',
              'namespace JonesRec.Holonomic.FirstK2ScalarGuards811',
              'open QSeries QSeries.RacahNewton Recon.PolynomialCircuit',
              'open JonesRec.Ore.Check.A811FirstK2Scalar','noncomputable section',
              'variable {K : Type*} [Field K]','set_option maxHeartbeats 2000000',
              'set_option maxRecDepth 100000','set_option exponentiation.threshold 100000000',
              'structure Regular (v N Y X : K) : Prop where']
    lines += ['  '+name+'_ne : '+value+' ≠ 0' for name,value in values.items()]
    lines += ['','theorem regular_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :',
              '    Regular v (v^n) (v^(2*k2)) (v^(2*k1)) := by',
              '  have hv : v ≠ 0 := Ore.QGeneric.ne_zero',
              '  refine ⟨hv,pow_ne_zero _ hv,pow_ne_zero _ hv,pow_ne_zero _ hv,',
              '    power_minus_ne v 2 (by omega),?_,?_,?_,?_,?_,?_⟩',
              '  · rw [← pow_mul,← pow_add]; exact power_minus_ne v _ (by omega)',
              '  · rw [← pow_add]; exact power_minus_ne v _ (by omega)',
              '  · rw [← pow_mul,← pow_add,← pow_add]; exact power_minus_ne v _ (by omega)',
              '  · rw [← pow_add]; exact power_minus_ne v _ (by omega)',
              '  · rw [← pow_mul,← pow_add,← pow_add]; exact power_minus_ne v _ (by omega)',
              '  · rw [← pow_mul]; exact power_difference_ne v _ _ (by omega)',
              '#print axioms regular_at','']
    for name,expression in expressions.items():
        lines += [f'def guard{name} : Expr 4 := {expression}',
            f'theorem guard{name}_ne (v N Y X : K) (h : Regular v N Y X) :',
            f'    eval ![v,N,Y,X] guard{name} ≠ 0 := by',
            f'  simpa [guard{name},eval,sub_eq_add_neg] using h.{name}_ne','']
    records=[]
    for index in INDICES:
        item=source['identities'][index];label=item['direction']+'_C'+str(item['component'])
        rawguards=[item['denominator'],*[t['denominator'] for t in item['original_rational_terms']]]
        groups=[];lookup={};refs=[]
        for rawguard in rawguards:
            key=json.dumps(rawguard,separators=(',',':'))
            if key not in lookup:lookup[key]=len(groups);groups.append((rawguard,factor(rawguard)))
            refs.append(lookup[key])
        lines += [f'namespace N{index}',f'open {label}']
        metadata=[]
        for j,(rawguard,(unit,factors)) in enumerate(groups):
            pieces=[f'(.int ({unit}))'];parts=[f'({unit} : K)'];proofs=['one_ne_zero' if unit==1 else '(neg_ne_zero.mpr one_ne_zero)']
            height=1
            for name,m in factors:
                pieces.append(f'(.pow guard{name} {m})');parts.append(f'(eval ![v,N,Y,X] guard{name})^{m}')
                proofs.append(f'(pow_ne_zero {m} (guard{name}_ne v N Y X h))')
                height*= (1 if name in ['v','N','Y','X'] else 2)**m
            body=balanced('mul',pieces,'(.int 1)');value,proof=products(parts,proofs)
            lines += [f'def g{j} : Expr 4 := {body}',
                f'theorem g{j}_ne (v N Y X : K) (h : Regular v N Y X) : eval ![v,N,Y,X] g{j} ≠ 0 := by',
                f'  have hn : ({value}) ≠ 0 := {proof}',
                f'  simpa only [g{j},eval,Int.cast_neg,Int.cast_one] using hn']
            metadata.append({'original_polynomial':rawguard,'unit':unit,'factors':factors,'mass':height})
        lines += ['def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits',
            'def factoredGuards : Fin 20 → Expr 4 := !['+', '.join('g'+str(r) for r in refs)+']',
            'theorem factor_binding (v N Y X : K) : ∀ i,',
            '    eval ![v,N,Y,X] (originalGuards i)=eval ![v,N,Y,X] (factoredGuards i) := by',
            '  intro i','  apply sub_eq_zero.mp','  fin_cases i']
        for pos,(rawguard,ref) in enumerate(zip(rawguards,refs)):
            guard=degree(rawguard,5);bound=max(guard[j] for j in [0,1,3,2])+1
            base=1 << max(1,(sum(abs(int(a)) for _,a,_ in rawguard)+metadata[ref]['mass']).bit_length())
            lines += [f'  · have hc := check_sound (.add (originalGuards ⟨{pos},by decide⟩)',
                f'      (.mul (.int (-1)) (factoredGuards ⟨{pos},by decide⟩))) {bound} {base} [{base}] 0 (by decide) ![v,N,Y,X]',
                '    simpa only [eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc']
        lines += ['theorem factored_ne (v N Y X : K) (h : Regular v N Y X) :',
            '    ∀ i, eval ![v,N,Y,X] (factoredGuards i) ≠ 0 := by','  intro i','  fin_cases i']
        lines += [f'  · exact g{ref}_ne v N Y X h' for ref in refs]
        lines += ['theorem original_common_ne (v N Y X : K) (h : Regular v N Y X) :',
            '    eval ![v,N,Y,X] originalCommon ≠ 0 := by',
            '  have hn := factored_ne v N Y X h 0','  rw [← factor_binding v N Y X 0] at hn',
            '  simpa only [originalGuards,Fin.cases_zero] using hn',
            'theorem original_denominators_ne (v N Y X : K) (h : Regular v N Y X) :',
            '    ∀ i, eval ![v,N,Y,X] (originalDenominatorCircuits i) ≠ 0 := by',
            '  intro i','  have hn := factored_ne v N Y X h i.succ',
            '  rw [← factor_binding v N Y X i.succ] at hn',
            '  simpa only [originalGuards,Fin.cases_succ] using hn',
            'theorem original_scalar_at (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ) (h2 : k2<n) :',
            '    ∑ i, eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalNumeratorCircuits i) /',
            '      eval ![v,v^n,v^(2*k2),v^(2*k1)] (originalDenominatorCircuits i) = 0 := by',
            '  have h := regular_at v n k1 k2 h2',
            '  exact original_rational_algebra _ (original_denominators_ne _ _ _ _ h)',
            '    (original_common_ne _ _ _ _ h)',
            '#print axioms factor_binding','#print axioms original_common_ne',
            '#print axioms original_denominators_ne','#print axioms original_scalar_at',f'end N{index}','']
        records.append({'source_index':index,'groups':metadata,'original_reference_indices':refs})
    lines += ['end','end JonesRec.Holonomic.FirstK2ScalarGuards811']
    OUTPUT.write_text('\n'.join(lines)+'\n')
    record={'source_sha256':SOURCE_SHA,'module_sha256':hashlib.sha256(OUTPUT.read_bytes()).hexdigest(),
            'original_variables':['v','N','X2','X1'],'records':records,'first_endpoint_I1_premise_required':False,
            'raw_preproduct_guards_asserted_nonzero':False,'kernel_build_passed':False,'ann_all_proved':False}
    target=ROOT/'out/holonomic_source/parallel_811/first_k2_scalar_guard_export.json'
    target.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({'output':str(OUTPUT),'guard_sets':len(records),'unique_polynomials':sum(len(r['groups']) for r in records)}))


if __name__=='__main__':main()
