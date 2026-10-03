#!/usr/bin/env python3
"""Bounded pure comparisons for the endpoint-safe terminal source geometry."""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'out/holonomic_source/parallel_811/actual_integrated_terminal_two_first_cleared_recipe_char0.json'
PIN='0f86b5d1ab0195b1c60bb20293b79edd119caf2c3a31ef5dc59a37c1634c93e4'


def main():
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=PIN:
        raise ValueError('Immutable canceled-pair recipe changed')
    data=json.loads(raw)
    ns='JonesRec.Holonomic.TerminalFirstBindings811'
    lines=['import JonesRec.Holonomic.TerminalFirstGuards811',
           'import JonesRec.Holonomic.TerminalFirstTransport811','',
           '/-! Pure literal source comparisons. U4 is the canceled unweighted',
           'pair and is compared with the independently proved actual channel',
           'matrix. Eneg and the literal Hgen tensor bridge retain original',
           'coordinates. No source vanishing or raw weighted endpoint is used. -/',
           f'namespace {ns}','open TerminalFirstRecipes811 Recon.PolynomialCircuit',
           'open scoped Matrix BigOperators','noncomputable section',
           'variable {K : Type*} [Field K]','set_option maxHeartbeats 3000000',
           'set_option maxRecDepth 100000']
    for i in [46,47,48,49,50,51,52,53,54,65]:
        lines += [f'theorem denominator_binding{i} (v N X : K) :',
                  f'    eval ![v,N,X] originalDenominator{i}=denominatorProduct{i} v N X := by',
                  f'  simp [originalDenominator{i},denominatorProduct{i},',
                  '    TerminalFirstGuards811.factor_binding,eval] <;> ring']
    lines += ['theorem original_one (v N X : K) : originalValue v N X 64=1 := by',
              '  change eval ![v,N,X] originalNumerator64/eval ![v,N,X] originalDenominator64=1',
              '  simp [originalNumerator64,originalDenominator64,eval]']
    def atom(i,expression):
        return [f'  have f{i} : {expression} ≠ 0 := by',
                f'    simpa [TerminalFirstGuards811.factor_binding] using',
                f'      h.nonzero {i} (by decide)']
    def guards(square):
        X='V^2' if square else 'X'
        result=[]
        for i,expr in [(0,X),(5,'v^3*N^2-1'),(6,'v^3*N^2+1'),
                       (15,'N'),(16,'v'),(17,'v-1'),(18,'v+1')]:
            result+=atom(i,expr)
        result += ['  have hd : v^2-1 ≠ 0 := by',
                   '    convert mul_ne_zero f17 f18 using 1 <;> ring',
                   '  have hp : v^6*N^4-1 ≠ 0 := by',
                   '    convert mul_ne_zero f5 f6 using 1 <;> ring']
        if square:
            result += ['  have hV : V ≠ 0 := by',
                       '    intro hz','    exact f0 (by simp [hz])']
        else:
            result+=atom(19,'X-v^2*N^2')
            result += ['  have hf : v^2*N^2-X ≠ 0 := by',
                       '    convert neg_ne_zero.mpr f19 using 1 <;> ring']
        return result
    def discharge(square):
        names=['f0','f5','f6','f15','f16','f17','f18','hd','hp']+(['hV'] if square else ['hf','f19'])
        return ['    field_simp (discharger := first','      | field_simp_discharge']+[
            f'      | simpa only [mul_comm,mul_left_comm,mul_assoc] using {name}' for name in names]+['    )','    ring']
    lines += ['theorem unweighted_pair_binding (v N V : K) (h : Regular v N (V^2)) :',
              '    unweightedPair4 v N (V^2)=TerminalFirstTransport811.expandedMatrix4 v N V := by']
    lines+=guards(True)+['  ext r c','  fin_cases r <;> fin_cases c']
    entries={(e['row'],e['column']):e['fraction_id'] for e in data['canceled_unweighted_pair4x4']['entries']}
    for r in range(4):
        for c in range(4):
            i=entries.get((r,c))
            if i is None:
                lines += ['  · simp [unweightedPair4,unweightedPair4Ids,'+
                          ','.join(f'unweightedPair4Ids{x}' for x in range(4))+
                          ',valueOpt,TerminalFirstTransport811.expandedMatrix4,'+
                          'ChannelLocalRational811.leafKExpanded,ChannelLocalRational811.nodeKExpanded,'+
                          'ChannelState811.upper,TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]']
            else:
                lines += [f'  · change eval ![v,N,V^2] originalNumerator{i}/eval ![v,N,V^2] originalDenominator{i} =',
                          f'      TerminalFirstTransport811.expandedMatrix4 v N V {r} {c}',
                          f'    rw [denominator_binding{i}]',
                          f'    simp [originalNumerator{i},denominatorProduct{i},eval,TerminalFirstGuards811.factor_binding,',
                          '      TerminalFirstTransport811.expandedMatrix4,ChannelLocalRational811.leafKExpanded,',
                          '      ChannelLocalRational811.nodeKExpanded,ChannelState811.upper,',
                          '      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]']
                lines+=discharge(True)
    lines += ['theorem negative_embedding_binding (v N X : K) (h : Regular v N X) :',
              '    negativeEmbedding4 v N X=TerminalFirstState811.negativeEmbedding v N X := by']
    lines+=guards(False)+['  ext r c','  fin_cases r <;> fin_cases c']
    entries={(e['row'],e['column']):e['fraction_id'] for e in data['actual_negative_terminal_embedding4x2']['entries']}
    for r in range(4):
        for c in range(2):
            i=entries.get((r,c))
            if i in (None,64):
                lines += ['  · simp [negativeEmbedding4,negativeEmbedding4Ids,negativeEmbedding4Ids0,negativeEmbedding4Ids1,',
                          '      negativeEmbedding4Ids2,negativeEmbedding4Ids3,valueOpt,original_one,',
                          '      TerminalFirstState811.negativeEmbedding,TerminalFirstState811.pairBits,',
                          '      finProdFinEquiv,Fin.divNat,Fin.modNat]']
            else:
                lines += ['  · change eval ![v,N,X] originalNumerator65/eval ![v,N,X] originalDenominator65 =',
                          f'      TerminalFirstState811.negativeEmbedding v N X {r} {c}',
                          '    rw [denominator_binding65]',
                          '    simp [originalNumerator65,denominatorProduct65,eval,TerminalFirstGuards811.factor_binding,',
                          '      TerminalFirstState811.negativeEmbedding,SecondSourceTerminalPoint811.negativeRatio,',
                          '      TerminalFirstState811.pairBits,finProdFinEquiv,Fin.divNat,Fin.modNat]']
                lines+=discharge(False)
    lines += ['theorem original_hgen_tensor (v N : K) (r : Fin 4) (c : Fin 16) :',
              '    originalHgen4x16 v N r c =',
              '      scalarConstraint2x8 v N ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).1',
              '        ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).1 *',
              '        (if ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm r).2=',
              '          ((finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm c).2 then 1 else 0) := by',
              '  fin_cases r <;> fin_cases c <;>',
              '    simp [originalHgen4x16,originalHgen4x16Ids,'+
              ','.join(f'originalHgen4x16Ids{i}' for i in range(4))+',',
              '      scalarConstraint2x8,scalarConstraint2x8Ids,scalarConstraint2x8Ids0,scalarConstraint2x8Ids1,',
              '      valueOpt,finProdFinEquiv,Fin.divNat,Fin.modNat]',
              '#print axioms unweighted_pair_binding','#print axioms negative_embedding_binding',
              '#print axioms original_hgen_tensor','end',f'end {ns}']
    target=ROOT/'lean/JonesRec/Holonomic/TerminalFirstBindings811.lean'
    text='\n'.join(lines)+'\n'
    if not target.exists() or target.read_text()!=text:
        target.write_text(text)
    print(json.dumps(dict(path=str(target),sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
                          source_sha256=PIN,ann_all_proved=False)))


if __name__=='__main__':
    main()
