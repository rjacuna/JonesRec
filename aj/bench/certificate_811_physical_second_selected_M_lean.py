"""Render small original M21-to-proved-source fraction leaves and sparse rows.

Only selected primitive-supported rows are exported. All cancellation witnesses
are exact signed integer polynomials; original named denominators establish
regularity before the reduced original M denominators are used.
"""
import argparse
import hashlib
import json
from pathlib import Path
from fractions import Fraction
from certificate_811_physical_second_local_readback import parse,times,plus,scale,ONE
from certificate_811_physical_second_primitive_raw_guards import divide,encode
from certificate_811_physical_second_local_lean02 import polynomial
from certificate_811_physical_second_local_lean00 import balanced

ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
DEST=ROOT/'lean/JonesRec/Holonomic/PhysicalSecondSelectedM811'
PIN='85db4155824d7ae1335c46bd19938e24ecc5598a3bccd3eb2ac3f37621bb9d58'
NS='JonesRec.Holonomic.PhysicalSecondSelectedM811'


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--check',action='store_true');ap.add_argument('--fraction-only',action='store_true');ap.add_argument('--rows',nargs='*',type=int);args=ap.parse_args()
    p=OUT/'actual_physical_e0_second_selected_M_actual_matrix_recipe.json';b=p.read_bytes()
    if hashlib.sha256(b).hexdigest()!=PIN:raise ValueError('selected original M recipe changed')
    data=json.loads(b);catalog=json.loads(Path(data['sources']['catalog']['path']).read_text())
    fids=sorted({r['original_M_fraction_id'] for r in data['selected_M86']});fmap={f:i for i,f in enumerate(fids)}
    pairs=[catalog['literal_coefficient_catalog'][i]['literal_flat_fraction'] for i in fids]
    records=[];rids={};location={}
    for r in data['selected_M86']:
        q=r['actual_matrix_recipe'];key=(r['original_M_fraction_id'],q['kind'],q.get('literal_pair_id'),q.get('literal_scalar_id'),q.get('node_upper_entry'))
        if key not in rids:rids[key]=len(records);records.append(r)
        location[r['row'],r['column']]=rids[key]
    if len(records)!=25:raise ValueError('complete original M named alias inventory changed')
    # Literal atom palette, retained signed factor units and multiplicities.
    rawatoms=['v','N','Y','Z','v^2-1','v^3*N^2-1','v^3*N^2+1','v^2*Y-1','v^4*N^2*Y-1','N^2-Y']
    from certificate_811_physical_second_selected_matrix_readback import polynomial_expression
    atoms=list(map(polynomial_expression,rawatoms));factorrecipes=[];quotients=[]
    for r in records:
        f=pairs[fmap[r['original_M_fraction_id']]];a=parse(f['numerator']);d=parse(f['denominator']);raw=r['exact_named_product_fraction'];rn=parse(raw['numerator']);rd=parse(raw['denominator'])
        q,rem=divide(rd,d)
        if rem or times(a,q)!=rn:raise ValueError('selected M cancellation quotient not exact polynomial')
        quotients.append(q);work=rd;factors=[]
        for i,atom in enumerate(atoms):
            m=0
            while work:
                candidate,rest=divide(work,atom)
                if rest:break
                work=candidate;m+=1
            if m:factors.append((i,m))
        if set(work)!={(0,0,0,0)} or work[(0,0,0,0)] not in [-1,1]:raise ValueError('original named M denominator has an unproved atom/unit')
        factorrecipes.append(dict(unit=int(work[(0,0,0,0)]),factors=factors))
    files={};head=f'/-! Original selected M86/source recipe SHA256 {PIN}. -/\n'
    s='import JonesRec.Holonomic.FirstK2RemainingBinding811\nimport JonesRec.Holonomic.SecondSourceAssembly811\n\n'+head+f'namespace {NS}.Data\nnoncomputable section\nvariable {{K : Type*}} [Field K]\n'
    for i,f in enumerate(pairs):
        for part in ['numerator','denominator']:s+=f'\ndef {part}{i} (v N Y Z : K) : K := {polynomial(f[part])}\n'
        s+=f'\ndef value{i} (v N Y Z : K) : K := numerator{i} v N Y Z/denominator{i} v N Y Z\n'
    for i,expr in enumerate(rawatoms):s+=f'\ndef atom{i} (v N Y Z : K) : K := {expr}\n'
    for i,r in enumerate(records):
        q=r['actual_matrix_recipe'];raw=r['exact_named_product_fraction']
        for part in ['numerator','denominator']:s+=f'\ndef raw{part.capitalize()}{i} (v N Y Z : K) : K := {polynomial(raw[part])}\n'
        s+=f'\ndef quotient{i} (v N Y Z : K) : K := {polynomial(encode(quotients[i]))}\n'
        if q['kind']=='original_remaining':expr=f'FirstK2RemainingRows811.originalValue v N Y Z {q["literal_pair_id"]}'
        else:
            sid=q.get('literal_scalar_id');n=q['node_upper_entry'];it,jt=[(0,0),(0,1),(1,1)][n]
            scalar=f'SecondSourceDirectBinding811.literalCoefficient v N Y {sid}' if sid is not None else 'SecondSourceChild811.childScalar v N Y'
            expr=f'({scalar})*ThirdSourceIndex811.nodeFlat v N Z Y {it} {jt}'
        s+=f'\ndef named{i} (v N Y Z : K) : K := {expr}\n'
    s+='\nstructure Regular (v N Y Z : K) : Prop where\n'
    for i in range(25):s+=f'  raw{i} : rawDenominator{i} v N Y Z ≠ 0\n'
    for row in data['supported_F_source_rows32']:
        ids=[f'(some {fmap[location_record["original_M_fraction_id"]]})' if (location_record:=next((a for a in data['selected_M86'] if a['row']==row and a['column']==c),None)) else 'none' for c in range(44)]
        s+=f'\ndef rowIds{row:02d} : Fin 44 → Option (Fin 21) := !['+','.join(ids)+']\n'
        vals='!['+','.join(f'value{i} v N Y Z' for i in range(21))+']'
        s+=f'\ndef row{row:02d} (v N Y Z : K) (j : Fin 44) : K := (rowIds{row:02d} j).elim 0 ({vals})\n'
    s+='end\n'+f'end {NS}.Data\n';files['Data.lean']=s
    s=f'import JonesRec.Holonomic.PhysicalSecondSelectedM811.Data\nimport Mathlib.Tactic.Ring\n\nnamespace {NS}.Polynomial\nopen {NS}.Data\nvariable {{K : Type*}} [Field K]\n'
    for i,r in enumerate(records):
        j=fmap[r['original_M_fraction_id']]
        for part in ['Numerator','Denominator']:
            s+=f'\ntheorem cancel{part}{i} (v N Y Z : K) : raw{part}{i} v N Y Z = {part.lower()}{j} v N Y Z*quotient{i} v N Y Z := by\n  unfold raw{part}{i} {part.lower()}{j} quotient{i}\n  ring\n#print axioms cancel{part}{i}\n'
        recipe=factorrecipes[i];exprs=[f'(atom{a} v N Y Z)^{m}' for a,m in recipe['factors']]
        if recipe['unit']==-1:exprs.insert(0,'(-1 : K)')
        s+=f'\ntheorem factor{i} (v N Y Z : K) : rawDenominator{i} v N Y Z = {balanced(exprs,"*")} := by\n  unfold rawDenominator{i} '+ ' '.join('atom'+str(a) for a,m in recipe['factors'])+'\n  ring\n#print axioms factor'+str(i)+'\n'
    s+=f'end {NS}.Polynomial\n';files['Polynomial.lean']=s
    s=f'''import JonesRec.Holonomic.PhysicalSecondSelectedM811.Polynomial

namespace {NS}.Guards
open {NS}.Data {NS}.Polynomial
variable {{K : Type*}} [Field K]

theorem regular (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y) (hZ : Z ≠ 0) :
    Regular v N Y Z := by
  have hc := FirstK2RemainingRows811.split_color3 v N Y h
  have hs0 : atom0 v N Y Z ≠ 0 := h.v_ne
  have hs1 : atom1 v N Y Z ≠ 0 := h.N_ne
  have hs2 : atom2 v N Y Z ≠ 0 := h.x3_ne
  have hs3 : atom3 v N Y Z ≠ 0 := hZ
  have hs4 : atom4 v N Y Z ≠ 0 := h.quantum
  have hs5 : atom5 v N Y Z ≠ 0 := hc.1
  have hs6 : atom6 v N Y Z ≠ 0 := hc.2
  have hs7 : atom7 v N Y Z ≠ 0 := h.self
  have hs8 : atom8 v N Y Z ≠ 0 := h.mixed
  have hs9 : atom9 v N Y Z ≠ 0 := h.interior
  constructor
'''
    def nz(xs):
        if len(xs)==1:return xs[0]
        i=len(xs)//2;return f'(mul_ne_zero {nz(xs[:i])} {nz(xs[i:])})'
    for i,recipe in enumerate(factorrecipes):
        terms=[f'(pow_ne_zero {m} hs{a})' for a,m in recipe['factors']]
        if recipe['unit']==-1:terms.insert(0,'(neg_ne_zero.mpr one_ne_zero)')
        s+=f'  · rw [factor{i}]\n    exact {nz(terms)}\n'
    s+=f'''
theorem regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) :
    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  exact regular _ _ _ _ (by simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk)
    (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))

#print axioms regular
#print axioms regular_at
end {NS}.Guards
''';files['Guards.lean']=s
    s=f'import JonesRec.Holonomic.PhysicalSecondSelectedM811.Guards\nimport JonesRec.Holonomic.PhysicalSecondLocalRational\n\nnamespace {NS}.Bindings\nopen {NS}.Data {NS}.Polynomial\nvariable {{K : Type*}} [Field K]\n'
    for i,r in enumerate(records):
        j=fmap[r['original_M_fraction_id']];q=r['actual_matrix_recipe']
        definitions=[f'named{i}',f'rawNumerator{i}',f'rawDenominator{i}']
        if q['kind']=='original_remaining':
            rid=q['literal_pair_id'];definitions += ['FirstK2RemainingRows811.originalValue',f'FirstK2RemainingRows811.originalNumerator{rid}',f'FirstK2RemainingRows811.originalDenominator{rid}','Recon.PolynomialCircuit.eval']
        else:
            definitions += ['ThirdSourceIndex811.nodeFlat','ChannelState811.upper']
            if q['kind']=='original_child':definitions+=['SecondSourceChild811.childScalar']
            else:definitions += ['SecondSourceDirectBinding811.literalCoefficient','SecondSourceDirectBinding811.literalNumerator','SecondSourceDirectBinding811.literalDenominator']
        s+=f'\ntheorem named_fraction{i} (v N Y Z : K) : named{i} v N Y Z = rawNumerator{i} v N Y Z/rawDenominator{i} v N Y Z := by\n'
        if q['kind']=='original_remaining':
            rid=q['literal_pair_id']
            s+=f'  change Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalNumerator{rid}/Recon.PolynomialCircuit.eval ![v,N,Y,Z] FirstK2RemainingRows811.originalDenominator{rid} = _\n'
            s+='  simp only ['+','.join(definitions[1:])+',Matrix.cons_val]\n  congr 1 <;> ring\n'
        else:
            nodefractions=[('-v*(v^2*Y*Z-1)','Z*(v^2-1)^2'),
                ('(v^2*N^2-Y)*(v^2*N^2-Z)','N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)'),
                ('(v^2*N^2-Y)*(v^4*N^2*Y-1)','N^2*Y*v*(v^2-1)^2')]
            nodeN,nodeD=nodefractions[q['node_upper_entry']]
            if q['kind']=='original_direct':scalar=f'SecondSourceDirectBinding811.literalNumerator v N Y {q["literal_scalar_id"]}/SecondSourceDirectBinding811.literalDenominator v N Y {q["literal_scalar_id"]}'
            else:scalar='-Y*(v^2-1)^2*(v^2*N^2-Y)/(v*(v^2*Y-1)^2*(N^2-Y))'
            s+=f'  change ({scalar})*(({nodeN})/({nodeD})) = _\n  rw [div_mul_div_comm]\n  congr 1 <;> simp only [rawNumerator{i},rawDenominator{i},SecondSourceDirectBinding811.literalNumerator,SecondSourceDirectBinding811.literalDenominator,Matrix.cons_val] <;> ring\n'
        s+=f'#print axioms named_fraction{i}\n'
        s+=f'''\ntheorem binding{i} (v N Y Z : K) (h : Regular v N Y Z) :
    value{j} v N Y Z=named{i} v N Y Z := by
  rw [named_fraction{i}]
  exact (PhysicalSecondLocalRational.reduce_fraction _ _ _ _ _ h.raw{i}
    (cancelNumerator{i} v N Y Z) (cancelDenominator{i} v N Y Z)).1.symm
#print axioms binding{i}
'''
    s+=f'end {NS}.Bindings\n';files['Bindings.lean']=s
    if not args.fraction_only:
        selectedrows=data['supported_F_source_rows32'] if args.rows is None else args.rows
        if any(r not in data['supported_F_source_rows32'] for r in selectedrows):raise ValueError('row outside original F support')
        for row in selectedrows:
            group,tail=divmod(row,4);rn=f'R{row:02d}';s=f'''import JonesRec.Holonomic.PhysicalSecondSelectedM811.Bindings
import Mathlib.Tactic.FinCases

namespace {NS}.{rn}
open {NS}.Data {NS}.Bindings
noncomputable section
variable {{K : Type*}} [Field K]

'''
            if group in [0,4]:expr=f'FirstK2RemainingRows811.originalRemaining v N Y Z {int(group==4)} {tail} j'
            elif group==10:expr=f'SecondSourceAssembly811.childRow v N Y Z {tail} (finProdFinEquiv.symm j)'
            else:
                incident={1:0,2:1,3:2,5:3,6:4,7:5,8:6,9:7}[group]
                expr=f'''let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm j
  if h : jd.1.val < 10 then
    SecondSourceDirectBinding811.originalIncidentMatrix v N Y {incident} ⟨jd.1.val,h⟩*
      SecondSourceDirectVolume811.tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) {tail} jd.2
  else 0'''
            s+=f'def flatRow (v N Y Z : K) (j : Fin 44) : K := {expr}\n'
            s+=f'''\ntheorem row_binding (v N Y Z : K) (h : Regular v N Y Z) (j : Fin 44) :
    row{row:02d} v N Y Z j=flatRow v N Y Z j := by
  fin_cases j
'''
            for col in range(44):
                inv=f'(finProdFinEquiv.symm ({col} : Fin 44) : Fin 11 × Fin 4)'
                start=f'  · have hj : {inv} = ({col//4},{col%4}) := by decide\n' if group not in [0,4] else '  · '
                if (row,col) not in location:
                    if group in [0,4]:
                        s+='  · change 0 = FirstK2RemainingRows811.originalValue v N Y Z 0\n    simp [FirstK2RemainingRows811.originalValue,FirstK2RemainingRows811.originalNumerator,FirstK2RemainingRows811.originalDenominator,FirstK2RemainingRows811.originalNumerator0,FirstK2RemainingRows811.originalDenominator0,Recon.PolynomialCircuit.eval]\n'
                    else:
                        s+=start+f'    simp [row{row:02d},rowIds{row:02d},flatRow,hj,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,ThirdSourceIndex811.nodeFlat,Boundary13State811.tailBits,ChannelState811.upper,Matrix.cons_val]\n'
                    continue
                i=location[row,col];record=records[i];q=record['actual_matrix_recipe'];value=f'value{fmap[record["original_M_fraction_id"]]} v N Y Z'
                if q['kind']=='original_remaining':target=f'FirstK2RemainingRows811.originalValue v N Y Z {q["literal_pair_id"]}'
                else:
                    n=q['node_upper_entry'];it,jt=[(0,0),(0,1),(1,1)][n]
                    scalar=f'SecondSourceDirectBinding811.literalCoefficient v N Y {q["literal_scalar_id"]}' if q['kind']=='original_direct' else 'SecondSourceChild811.childScalar v N Y'
                    target=f'({scalar})*ThirdSourceIndex811.nodeFlat v N Z Y {it} {jt}'
                if group in [0,4]:s+=f'  · change {value} = {target}\n'
                else:s+=start+f'''    have ht : Boundary13State811.tailBits ({tail} : Fin 4) = ({tail//2},{tail%2}) := by decide
    have hd : Boundary13State811.tailBits ({col%4} : Fin 4) = ({col%4//2},{col%2}) := by decide
    change {value} = flatRow v N Y Z ({col} : Fin 44)
    norm_num [flatRow,hj,ht,hd,SecondSourceAssembly811.childRow,SecondSourceChild811.flatChildMatrix,SecondSourceDirectBinding811.originalIncidentMatrix,SecondSourceDirectVolume811.tailNodeMatrix,Matrix.cons_val]
    change {value} = {target}
'''
                s+=f'    simpa only [named{i},mul_one] using binding{i} v N Y Z h\n'
            s+=f'''\ntheorem actual_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k2<n) (j : Fin 44) :
    row{row:02d} v (v^n) ((v^k2)^2) ((v^k3)^2) j=
      SecondSourceAssembly811.serializedMatrix v n k2 k3 {row} j := by
  rw [row_binding _ _ _ _ ({NS}.Guards.regular_at v n k2 k3 hk)]
'''
            if group in [0,4]:
                s+=f'  change FirstK2RemainingRows811.originalRemaining v (v^n) ((v^k2)^2) ((v^k3)^2) {int(group==4)} {tail} j = _\n  exact FirstK2RemainingBinding811.original_remaining_matrix_at v n k2 k3 hk {int(group==4)} {tail} j\n'
            else:s+='  rfl\n'
            s+=f'#print axioms row_binding\n#print axioms actual_matrix_at\nend\nend {NS}.{rn}\n';files[rn+'.lean']=s
        if selectedrows==data['supported_F_source_rows32']:
            s=''.join(f'import JonesRec.Holonomic.PhysicalSecondSelectedM811.R{r:02d}\n' for r in selectedrows)
            s+=f'''\nnamespace {NS}.Assembly
open scoped Matrix BigOperators
noncomputable section
variable {{K : Type*}} [Field K]

def sourceRows32 : Fin 32 → Fin 44 := ![{','.join(map(str,selectedrows))}]

def selectedMatrix (v N Y Z : K) : Matrix (Fin 32) (Fin 44) K :=
  ![{','.join(f'Data.row{r:02d} v N Y Z' for r in selectedrows)}]

theorem actual_selected_matrix_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2<n) (i : Fin 32) (j : Fin 44) :
    selectedMatrix v (v^n) ((v^k2)^2) ((v^k3)^2) i j=
      SecondSourceAssembly811.serializedMatrix v n k2 k3 (sourceRows32 i) j := by
  fin_cases i
'''
            for r in selectedrows:
                s+=f'  · change Data.row{r:02d} _ _ _ _ j = SecondSourceAssembly811.serializedMatrix v n k2 k3 {r} j\n    exact R{r:02d}.actual_matrix_at v n k2 k3 hk j\n'
            s+='''
theorem actual_selected_source_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2<n) (i : Fin 32) :
    ThirdEndpointSource811.serializedSource44 v n (k2+1) k3 (sourceRows32 i)=
      (selectedMatrix v (v^n) ((v^k2)^2) ((v^k3)^2)).mulVec
        (ThirdEndpointSource811.serializedSource44 v n k2 k3) i := by
  rw [SecondSourceAssembly811.actual_serialized_k2 v n k2 k3 hk]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [actual_selected_matrix_at v n k2 k3 hk i j]

#print axioms actual_selected_matrix_at
#print axioms actual_selected_source_k2
end
end '''+NS+'.Assembly\n'
            files['Assembly.lean']=s
    for name,text in files.items():
        path=DEST/name
        if args.check:
            if path.read_text()!=text:raise ValueError('selected M renderer byte mismatch: '+name)
        else:
            DEST.mkdir(parents=True,exist_ok=True)
            if not path.exists() or path.read_text()!=text:path.write_text(text)
    manifest=dict(schema='physical.second.selected.M.lean.renderer.v1',source_pin=PIN,original_fraction_ids21=fids,
        named_bindings25=[dict(named_id=i,original_fraction_id=r['original_M_fraction_id'],actual_matrix_recipe=r['actual_matrix_recipe'],integer_cancellation_quotient=encode(quotients[i]),signed_raw_denominator_factor_recipe=factorrecipes[i]) for i,r in enumerate(records)],
        sparse_position_to_named_id=[[r,c,i] for (r,c),i in sorted(location.items())],
        rendered_paths=[str(DEST/n) for n in files],row_wrappers_rendered=not args.fraction_only,
        renderer_alone_proves_kernel_binding=False,kernel_checks_artifact='actual_physical_e0_second_selected_M_bounded_kernel_checks.json')
    mp=OUT/'actual_physical_e0_second_selected_M_lean_manifest.json'
    if args.check:
        if json.loads(mp.read_text())!=json.loads(json.dumps(manifest)):raise ValueError('selected M manifest changed')
    else:mp.write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps(dict(original_fraction_count=21,named_bindings=25,modules=list(files),byte_regenerated=args.check)),flush=True)


if __name__=='__main__':main()
