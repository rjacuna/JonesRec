"""Export kernel-only factor proofs for the complete source denominator bank."""
import hashlib,json,sys
from pathlib import Path
from certificate_811_third_guard_factors import emit
from certificate_lean_original_readback import decode
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
DEST=ROOT/'lean/JonesRec/Holonomic/TargetClosureSourceDenominators811'
# The immutable producer inventory contains very large rational normalization
# units. They are parsed for exact replay, never packed into polynomial checks.
sys.set_int_max_str_digits(0)


def canonical(terms):
    result=[]
    for ex,num,den in terms:
        if len(ex)!=2 or den!='1':raise ValueError('expected integral bivariate coefficients')
        result.append((tuple(ex)+(0,),int(num)))
    return tuple(sorted(result))


def main():
    source=OUT/'actual_raw9_complete_source_denominator_inventory.json';raw=source.read_bytes();data=json.loads(raw)
    if data['source_rows']!=242 or not data['exact_factor_products_checked']:raise ValueError('incomplete source denominator bank')
    DEST.mkdir(exist_ok=True);prefix='JonesRec.Holonomic.TargetClosureSourceDenominators811'
    header=['import JonesRec.Holonomic.TargetClosureKernelGuards811','import JonesRec.Recon.PackedModularCircuit',
        '/-! Exact factors of the242-row source coefficient bank. Primitive and',
        'source semantics are separate obligations. Inventory SHA256: '+hashlib.sha256(raw).hexdigest()+' -/',
        'namespace '+prefix,'open Recon.PolynomialCircuit TargetClosureKernelGuards811','noncomputable section',
        'variable {K : Type*} [Field K] [Algebra ℚ K]',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 2000000','set_option exponentiation.threshold 100000000']
    lines=header.copy();definitions={};masses=[];degrees=[]
    for i,item in enumerate(data['atoms']):
        ts=canonical(item['literal_terms']);name='P'+str(i);definitions[name]=emit(ts)
        masses.append(sum(abs(c) for _,c in ts));degrees.append([max(e[j] for e,_ in ts) for j in range(3)])
        lines.extend([f'def {name} : Expr 3 := {definitions[name]}',
            f'theorem {name}_ne (v N X : K) (h : SourceRegular v N) :',
            f'    eval ![v,N,X] {name} ≠ 0 := by',f'  convert h.{item["field"]} using 1',
            f'  all_goals simp [{name},eval]','  all_goals ring'])
    lines.extend(['end','end '+prefix]);(DEST/'Atoms.lean').write_text('\n'.join(lines)+'\n')
    patterns=[];pattern_lookup={};bindings=[]
    for entry in data['denominators']:
        ts=canonical(entry['literal_terms']);unit,unitden=map(int,entry['rational_unit'])
        if not unit or unitden!=1:raise ValueError('expected nonzero integral primitive product unit')
        if any(c % unit for _,c in ts):raise ArithmeticError('nonintegral normalized denominator')
        normalized=tuple((ex,c//unit) for ex,c in ts)
        key=tuple(tuple(item) for item in entry['multiplicities'])
        if key not in pattern_lookup:
            pattern_lookup[key]=len(patterns)
            patterns.append(dict(index=len(patterns),terms=normalized,multiplicities=key))
        elif patterns[pattern_lookup[key]]['terms']!=normalized:
            raise ArithmeticError('factor pattern has inconsistent normalized polynomial')
        # Preserve the complete map, but do not put the giant unit in a Lean
        # polynomial circuit. Nonzero constant multiplication is a generic lemma.
        bindings.append(dict(denominator_index=entry['index'],pattern_index=pattern_lookup[key],
            unit_sha256=hashlib.sha256(str(unit).encode()).hexdigest(),unit_nonzero=True))
    chunks=[];proofs=[]
    for start in range(0,len(patterns),8):
        lines=['import '+prefix+'.Atoms']+header[2:]
        for entry in patterns[start:start+8]:
            i=entry['index'];ts=entry['terms']
            product='(.int (1))';fieldproduct='(1 : K)';proof='one_ne_zero';mass=1;degree=[0,0,0]
            for atom,e in entry['multiplicities']:
                product=f'(.mul {product} (.pow P{atom} {e}))';fieldproduct=f'({fieldproduct}*(eval ![v,N,X] P{atom})^{e})'
                proof=f'(mul_ne_zero {proof} (pow_ne_zero {e} (P{atom}_ne v N X h)))'
                mass*=masses[atom]**e;degree=[a+e*b for a,b in zip(degree,degrees[atom])]
            original=emit(ts)
            if decode(original,3)!=decode(product,3,definitions):raise ArithmeticError('literal factor product exporter failed')
            limit=max(degree+[max(e[j] for e,_ in ts) for j in range(3)])+1
            total=mass+sum(abs(c) for _,c in ts);base=1<<max(1,total.bit_length())
            lines.extend([f'namespace D{i}',f'def original : Expr 3 := {original}',f'def factored : Expr 3 := {product}',
                'def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)',
                'theorem factor_binding (v N X : K) :',
                '    eval ![v,N,X] original = eval ![v,N,X] factored := by',
                '  apply sub_eq_zero.mp',f'  have hc := check_sound crossCircuit {limit} {base} [{base}] 0 (by decide) ![v,N,X]',
                '  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc',
                'theorem denominator_ne (v N X : K) (h : SourceRegular v N) :',
                '    eval ![v,N,X] original ≠ 0 := by','  rw [factor_binding]',
                f'  have hn : {fieldproduct} ≠ 0 := {proof}',
                '  simpa only [factored,eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat] using hn',
                'theorem scaled_denominator_ne (v N X : K) (h : SourceRegular v N)',
                '    (u : ℤ) (hu : u ≠ 0) : (u : K) * eval ![v,N,X] original ≠ 0 := by',
                '  letI : CharZero K := Algebra.charZero_of_charZero ℚ K',
                '  apply mul_ne_zero _ (denominator_ne v N X h)',
                '  exact_mod_cast hu',
                'theorem actual_denominator_ne (v : K) (hv : Transcendental ℚ v) (n : ℕ) :',
                '    eval ![v,v^n,(0 : K)] original ≠ 0 :=',
                '  denominator_ne _ _ _ (source_regular_at v hv n)',
                '#print axioms factor_binding','#print axioms denominator_ne','#print axioms scaled_denominator_ne',
                '#print axioms actual_denominator_ne',f'end D{i}'])
            proofs.append(dict(index=i,degree_guard=limit,packing_base=base))
        lines.extend(['end','end '+prefix]);name='Batch'+str(start//8);chunks.append(name)
        (DEST/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    (DEST.parent/'TargetClosureSourceDenominators811.lean').write_text('\n'.join('import '+prefix+'.'+name for name in chunks)+'\n')
    report=dict(status='normalized_source_denominator_kernel_export',inventory_sha256=hashlib.sha256(raw).hexdigest(),
        source_rows=242,denominators=len(bindings),normalized_patterns=len(proofs),bindings=bindings,
        normalized_unit_replay_checked=True,chunks=chunks,checks=proofs,kernel_build_passed=False,
        source_row_semantics_bound=False,symbolic_target_closure_proved=False)
    (OUT/'actual_raw9_source_denominator_lean_export.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['checks','chunks','bindings']}))


if __name__=='__main__':main()
