"""Export pinned original174 input/six moment rows with explicit absent-zero.

Kernel aliases describe literal data only. Actual C174→source transport is a
separate obligation; matching survey classes is not treated as its proof.
"""
import hashlib
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
PACKET_SHA='2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff'
ADDRESS_SHA='3541ee6c3e5b4dbb9ec54b23582b610d17e03afe5a9c185c8994b48fcee44b18'


def polynomial(terms):
    result='(.int 0)'
    for exponents,numerator,denominator in terms:
        numerator=int(numerator);denominator=int(denominator)
        if len(exponents)!=3 or any(type(i) is not int or i<0 for i in exponents) or denominator<=0:
            raise ValueError('invalid pinned literal polynomial')
        term=f'(.int ({numerator}))'
        if denominator!=1:term=f'(.mul {term} (.inv (.int ({denominator}))))'
        for i,power in enumerate(exponents):
            if power:term=f'(.mul {term} (.pow (.var {i}) {power}))'
        result=f'(.add {result} {term})'
    return result


def vector(entries):return '!['+', '.join(entries)+']'


def main():
    packet=OUT/'actual_physical_e0_pullback_char0_recipe.json'
    address=OUT/'skein_811_offset1_original174_literal_addresses.json'
    if hashlib.sha256(packet.read_bytes()).hexdigest()!=PACKET_SHA or hashlib.sha256(address.read_bytes()).hexdigest()!=ADDRESS_SHA:
        raise ArithmeticError('immutable input changed')
    data=json.loads(packet.read_text());addresses=json.loads(address.read_text())['slots']
    C=dict(data['vectors']['original_C174_physical_row']);O=dict(data['vectors']['generic_old_main_moment1068'])
    for j,row in enumerate(addresses):
        if row['coupled_slot']!=j or row['input']['fraction_id']!=C.get(j):raise ArithmeticError('input address differs')
        for k,out in enumerate(row['outputs']):
            if out['row_address']!=174*k+j or out['fraction_id']!=O.get(174*k+j):raise ArithmeticError('output address differs')
    destination=ROOT/'lean/JonesRec/Skein/K811PhysicalOffset1Literals.lean'
    if destination.exists():raise ValueError('preserve completed Lean literal source')
    zero=[8,9,34,35,36,37,46,47,48,49,54,55,58,59,66,67,70,71,74,75,82,83,86,87,90,91,102,103,106,107,110,111,122,123,124,125,130,131,138,139,140,141,142,143,150,151,154,155,156,157,164,165,170,171]
    if any(j in C or any(174*k+j in O for k in range(6)) for j in zero):raise ArithmeticError('zero class differs')
    used=sorted(set(C.values())|set(O.values()))
    lines=['import JonesRec.Holonomic.PhysicalReductionOffset1Coordinate0Witness811',
      '/-! Pinned literal input C[0,j] and six compressed output rows of offset1.',
      f'Packet SHA256 {PACKET_SHA}. Missing sparse addresses denote explicit zero;',
      'fraction0 is nonzero. This file proves literal aliases, not actual C174 source transport. -/',
      'namespace JonesRec.Skein.K811PhysicalOffset1Literals',
      'set_option maxHeartbeats 0','set_option maxRecDepth 100000']
    for i in used:
        fraction=data['literal_fraction_catalog'][i]
        lines += [f'def numerator{i} : Recon.RationalCircuit.Expr 3 := {polynomial(fraction["numerator"])}',
                  f'def denominator{i} : Recon.RationalCircuit.Expr 3 := {polynomial(fraction["denominator"])}',
                  f'def fraction{i} : Recon.RationalCircuit.Expr 3 := .mul numerator{i} (.inv denominator{i})']
    lines += ['def literalFraction : ℕ → Recon.RationalCircuit.Expr 3']+[f'  | {i} => fraction{i}' for i in used]+['  | _ => .int 0',
      'def decode : Option ℕ → Recon.RationalCircuit.Expr 3','  | none => .int 0','  | some i => literalFraction i']
    def option(i):return 'none' if i is None else f'(some {i})'
    lines += ['def inputCode : Fin 174 → Option ℕ := '+vector([option(C.get(j)) for j in range(174)]),
      'def outputCode : Fin 6 → Fin 174 → Option ℕ := '+vector([vector([option(O.get(174*k+j)) for j in range(174)]) for k in range(6)]),
      'def originalInput (j : Fin 174) : Recon.RationalCircuit.Expr 3 := decode (inputCode j)',
      'def originalOutput (k : Fin 6) (j : Fin 174) : Recon.RationalCircuit.Expr 3 := decode (outputCode k j)',
      'def class0Coordinates : Fin 4 → Fin 174 := ![0,1,4,5]',
      'def class0Output : Fin 6 → Recon.RationalCircuit.Expr 3 := ![fraction31,fraction32,.int 0,.int 0,.int 0,.int 0]',
      'def zeroCoordinates : Fin 54 → Fin 174 := '+vector(list(map(str,zero))),
      'theorem class0_input_alias (c : Fin 4) : originalInput (class0Coordinates c) = fraction0 := by',
      '  fin_cases c <;> rfl',
      'theorem class0_output_alias (c : Fin 4) (k : Fin 6) :',
      '    originalOutput k (class0Coordinates c) = class0Output k := by',
      '  fin_cases c <;> fin_cases k <;> rfl',
      'theorem zero_input_alias (c : Fin 54) : originalInput (zeroCoordinates c) = .int 0 := by',
      '  fin_cases c <;> rfl',
      'theorem zero_output_alias (c : Fin 54) (k : Fin 6) : originalOutput k (zeroCoordinates c) = .int 0 := by',
      '  fin_cases c <;> fin_cases k <;> rfl',
      'noncomputable section','variable {K : Type*} [Field K]',
      'theorem fraction0_eval (v N Z : K) :',
      '    Recon.RationalCircuit.eval ![v,N,Z] fraction0 =',
      '      Holonomic.PhysicalFirstLiteral811.numerator0_1 v N Z / Holonomic.PhysicalFirstLiteral811.denominator0_1 v N Z := by',
      '  simp only [fraction0,numerator0,denominator0,Recon.RationalCircuit.eval,',
      '    Holonomic.PhysicalFirstLiteral811.numerator0_1,Holonomic.PhysicalFirstLiteral811.denominator0_1]',
      '  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]',
      '  rw [div_eq_mul_inv]', '  congr 1 <;> ring',
      'theorem fraction31_eval (v N Z : K) :',
      '    Recon.RationalCircuit.eval ![v,N,Z] fraction31 =',
      '      Holonomic.PhysicalReductionOffset1Coordinate0Witness811.outputCoefficient0 v N Z := by',
      '  simp [fraction31,numerator31,denominator31,Recon.RationalCircuit.eval,',
      '    Holonomic.PhysicalReductionOffset1Coordinate0Witness811.outputCoefficient0,',
      '    Holonomic.PhysicalReductionOffset1Coordinate0Witness811.xs,',
      '    Holonomic.PhysicalReductionOffset1Coordinate0.node10]',
      '  congr 1 <;> ring',
      'theorem fraction32_eval (v N Z : K) :',
      '    Recon.RationalCircuit.eval ![v,N,Z] fraction32 =',
      '      Holonomic.PhysicalReductionOffset1Coordinate0Witness811.outputCoefficient174 v N Z := by',
      '  simp [fraction32,numerator32,denominator32,Recon.RationalCircuit.eval,',
      '    Holonomic.PhysicalReductionOffset1Coordinate0Witness811.outputCoefficient174,',
      '    Holonomic.PhysicalReductionOffset1Coordinate0Witness811.xs,',
      '    Holonomic.PhysicalReductionOffset1Coordinate0.node13]',
      '  congr 1 <;> ring','end']
    for name in ['class0_input_alias','class0_output_alias','zero_input_alias','zero_output_alias','fraction0_eval','fraction31_eval','fraction32_eval']:
        lines.append(f'#print axioms {name}')
    lines += ['end JonesRec.Skein.K811PhysicalOffset1Literals','']
    destination.write_text('\n'.join(lines))
    print(json.dumps(dict(source=str(destination),fractions=len(used),original_inputs=174,moment_outputs=1044,class0_slots=4,zero_slots=54,actual_C174_source_bridge_proved=False)))


if __name__=='__main__':main()
