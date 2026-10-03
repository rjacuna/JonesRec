#!/usr/bin/env python3
"""Bounded kernel leaves for the literal first-flux shifted preproduct.

Six nonzero components are checked independently; the two literal zero
components are handled by the aggregate. No weighted endpoint is evaluated.
"""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'out/holonomic_source/parallel_811/actual_integrated_terminal_two_first_cleared_recipe_char0.json'
PIN='0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'
DIRECTORY=ROOT/'lean/JonesRec/Holonomic/TerminalFirstShiftBinding811'
NS='JonesRec.Holonomic.TerminalFirstShiftBinding811'
ATOMS=['X','v^2*X-1','v^2*N^2+1','1-v^2+v^4*N^2','v^4*N^2*X-1',
       'v^3*N^2-1','v^3*N^2+1','1-N^2-v^2*N^2+v^4*N^4','v^4*X-1',
       'v^6*N^2*X-1','v*N-1','v*N+1','v^2*N-1','v^2*N+1','X-N^2',
       'N','v','v-1','v+1','X-v^2*N^2']


def write(path,lines):
    text='\n'.join(lines)+'\n'
    if not path.exists() or path.read_text()!=text:
        path.write_text(text)


def header(imports,namespace):
    return ['import '+name for name in imports]+['',f'namespace {namespace}',
       'open TerminalFirstRecipes811 Recon.PolynomialCircuit','noncomputable section',
       'variable {K : Type*} [Field K]','set_option maxHeartbeats 5000000',
       'set_option maxRecDepth 100000']


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:
        raise ValueError('Immutable original first primitive changed')
    data=json.loads(raw)
    pairs=[]
    for row in data['scalar_first_primitive_rows']:
        r=row['scalar_constraint_row']
        b={e['column']:e['fraction_id'] for e in row['physical_flux4']}
        c={e['column']:e['fraction_id'] for e in row['canceled_divided_shifted_flux4']}
        if set(b)!=set(c):
            raise ValueError('Original shifted component support differs')
        pairs += [(r,col,b[col],c[col]) for col in b]
    if pairs!=[(0,0,0,8),(0,1,1,9),(0,2,2,10),(0,3,3,11),(1,2,24,28),(1,3,25,29)]:
        raise ValueError('Original component selectors changed')
    DIRECTORY.mkdir(parents=True,exist_ok=True)
    ids=sorted({45}|{i for _,_,b,c in pairs for i in (b,c)})
    lines=header(['JonesRec.Holonomic.TerminalFirstGuards811'],NS+'.Denominators')
    for i in ids:
        lines += [f'theorem binding{i} (v N X : K) :',
                  f'    eval ![v,N,X] originalDenominator{i}=denominatorProduct{i} v N X := by',
                  f'  simp [originalDenominator{i},denominatorProduct{i},TerminalFirstGuards811.factor_binding,eval] <;> ring',
                  f'#print axioms binding{i}']
    lines += ['end',f'end {NS}.Denominators']
    write(DIRECTORY/'Denominators.lean',lines)
    modules=[]
    for r,col,b,c in pairs:
        module=f'R{r}C{col}'
        modules.append(module)
        lines=header([NS+'.Denominators'],NS+'.'+module)
        lines += ['open Denominators',
                  'theorem original_factor (v N X : K) (h : Regular v N X) :',
                  f'    physicalFlux4 v N (v^2*X) {r} {col} =',
                  f'      preproductD v N X * dividedFlux4 v N X {r} {col} := by']
        for i,expr in enumerate(ATOMS):
            if i==14:
                continue
            lines += [f'  have f{i} : {expr} ≠ 0 := by',
                      f'    simpa [TerminalFirstGuards811.factor_binding] using h.nonzero {i} (by decide)']
        lines += [f'  change eval ![v,N,v^2*X] originalNumerator{b}/eval ![v,N,v^2*X] originalDenominator{b} =',
                  '    (eval ![v,N,X] originalNumerator45/eval ![v,N,X] originalDenominator45)*',
                  f'      (eval ![v,N,X] originalNumerator{c}/eval ![v,N,X] originalDenominator{c})',
                  f'  rw [binding{b},binding45,binding{c}]',
                  f'  simp [originalNumerator{b},originalNumerator45,originalNumerator{c},',
                  f'    denominatorProduct{b},denominatorProduct45,denominatorProduct{c},',
                  '    TerminalFirstGuards811.factor_binding,eval]',
                  '  field_simp (discharger := first','    | field_simp_discharge']
        lines += [f'    | (convert f{i} using 1 <;> ring)' for i in range(20) if i!=14]
        lines += ['  )','  ring','#print axioms original_factor','end',f'end {NS}.{module}']
        write(DIRECTORY/(module+'.lean'),lines)
    lines=header([NS+'.'+name for name in modules],NS)
    lines += ['theorem original_shift_factor (v N X : K) (h : Regular v N X) (r : Fin 2) :',
              '    physicalFlux4 v N (v^2*X) r=',
              '      fun c => preproductD v N X * dividedFlux4 v N X r c := by',
              '  funext c','  fin_cases r <;> fin_cases c']
    for r in range(2):
        for c in range(4):
            if (r,c) in [(1,0),(1,1)]:
                lines += ['  · simp [physicalFlux4,physicalFlux4Ids,physicalFlux4Ids0,physicalFlux4Ids1,',
                          '      dividedFlux4,dividedFlux4Ids,dividedFlux4Ids0,dividedFlux4Ids1,valueOpt]']
            else:
                lines += [f'  · exact R{r}C{c}.original_factor v N X h']
    lines += ['theorem preproduct_raw_identity (v N X : K) :',
              '    preproductD v N X=',
              '      -(X-N^2)*(v^2*X-1)^2*(v^4*N^2*X-1)/',
              '        (N^2*X^2*(v-1)^4*(v+1)^4) := by',
              '  change eval ![v,N,X] originalNumerator45/eval ![v,N,X] originalDenominator45 = _',
              '  rw [Denominators.binding45]',
              '  have hn : eval ![v,N,X] originalNumerator45 =',
              '      -(X-N^2)*(v^2*X-1)^2*(v^4*N^2*X-1) := by',
              '    simp [originalNumerator45,eval] <;> ring',
              '  have hd : denominatorProduct45 v N X = N^2*X^2*(v-1)^4*(v+1)^4 := by',
              '    have f0 : factorValue v N X 0 = X := by simpa using TerminalFirstGuards811.factor_binding v N X 0',
              '    have f15 : factorValue v N X 15 = N := by simpa using TerminalFirstGuards811.factor_binding v N X 15',
              '    have f17 : factorValue v N X 17 = v-1 := by simpa using TerminalFirstGuards811.factor_binding v N X 17',
              '    have f18 : factorValue v N X 18 = v+1 := by simpa using TerminalFirstGuards811.factor_binding v N X 18',
              '    rw [denominatorProduct45,f0,f15,f17,f18]',
              '    ring',
              '  rw [hn,hd]',
              '#print axioms original_shift_factor','#print axioms preproduct_raw_identity',
              'end',f'end {NS}']
    write(DIRECTORY.parent/'TerminalFirstShiftBinding811.lean',lines)
    print(json.dumps(dict(source_sha256=PIN,denominator_ids=ids,component_pairs=pairs,
                          modules=[NS+'.Denominators']+[NS+'.'+name for name in modules]+[NS],ann_all_proved=False)))


if __name__=='__main__':
    main()
