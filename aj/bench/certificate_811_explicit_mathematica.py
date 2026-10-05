#!/usr/bin/env python3
"""Compile the explicit 8_11 comparison into a guarded Wolfram calculation.

This is an arithmetic expression compiler, not a numerical pilot. The only
operator inputs are the fourteen stored Ahat coefficients. q and z=q^s stay
symbolic. The output is the actual M124 interior and boundary row, which is
an intermediate obligation in proving equality with the thirteen-seed H.
Run the entire program with aj/memory_guard.py.
"""
from fractions import Fraction
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

from certificate_811_spectral_normalform import (
    whole_target_interior, whole_target_endpoint,
)

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/qholo/811_explicit_comparison'
RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


class Arithmetic:
    """Shared exact expression DAG; no field computation or specialization."""
    def __init__(self):
        self.nodes = []
        self.known = {}

    def constant(self, value):
        if isinstance(value, Expression):
            if value.owner is not self:
                raise ValueError('mixed expression owners')
            return value
        return Expression(self, None, Fraction(value))

    def atom(self, name):
        return self.node('atom', name)

    def node(self, operation, *args):
        key = (operation,) + args
        if key not in self.known:
            self.known[key] = len(self.nodes)
            self.nodes.append(key)
        return Expression(self, self.known[key], None)

    def binary(self, operation, left, right):
        a, b = self.constant(left), self.constant(right)
        if a.value is not None and b.value is not None:
            return self.constant({'add': lambda: a.value+b.value,
                                  'mul': lambda: a.value*b.value,
                                  'div': lambda: a.value/b.value}[operation]())
        if operation == 'add':
            if a.value == 0: return b
            if b.value == 0: return a
        if operation == 'mul':
            if a.value == 0 or b.value == 0: return self.constant(0)
            if a.value == 1: return b
            if b.value == 1: return a
        if operation == 'div':
            if b.value == 0: raise ZeroDivisionError('literal zero denominator')
            if a.value == 0: return self.constant(0)
            if b.value == 1: return a
        return self.node(operation, a.key(), b.key())

    @staticmethod
    def reference(key):
        if key[0] == 'node': return f't[{key[1]}]'
        value = key[1]
        return str(value.numerator) if value.denominator == 1 else f'({value.numerator}/{value.denominator})'

    def emit(self, stream, outputs):
        symbols = {'add': '+', 'mul': '*', 'div': '/'}
        needed = set()
        pending = [x.index for x in outputs if isinstance(x,Expression) and x.index is not None]
        while pending:
            i = pending.pop()
            if i in needed: continue
            needed.add(i)
            pending.extend(arg[1] for arg in self.nodes[i][1:]
                           if isinstance(arg,tuple) and arg[0]=='node')
        last_use = {i:i for i in needed}
        dependent = {}
        for i,node in enumerate(self.nodes):
            if i not in needed: continue
            parents = [arg[1] for arg in node[1:] if isinstance(arg,tuple) and arg[0]=='node']
            dependent[i] = (node[0]=='atom' and 'heldActual[' in node[1]) or any(dependent[j] for j in parents)
            for j in parents: last_use[j] = i
        for x in outputs:
            if isinstance(x,Expression) and x.index is not None: last_use[x.index]=len(self.nodes)
        release = {}
        for i,last in last_use.items(): release.setdefault(last,[]).append(i)
        for i, node in enumerate(self.nodes):
            if i not in needed: continue
            op, *args = node
            if op == 'atom': rhs = args[0]
            elif op == 'pow': rhs = f'({self.reference(args[0])})^({args[1]})'
            else: rhs = f'({self.reference(args[0])}){symbols[op]}({self.reference(args[1])})'
            if op != 'atom':
                rhs = f'Collect[{rhs},heldCoefficients,Cancel]' if dependent[i] else f'Cancel[{rhs}]'
            stream.write(f't[{i}]={rhs};\n')
            for dead in release.get(i,[]): stream.write(f't[{dead}]=.;\n')
            if i and i % 10000 == 0:
                stream.write(f'phase["explicit_arithmetic",<|"nodes"->{i}|>];\n')


class Expression:
    def __init__(self, owner, index, value):
        self.owner, self.index, self.value = owner, index, value
    def key(self): return ('constant', self.value) if self.value is not None else ('node', self.index)
    def __bool__(self): return self.value != 0
    def __eq__(self, other):
        try: other = self.owner.constant(other)
        except (TypeError, ValueError): return False
        return self.key() == other.key()
    def __add__(self, other): return self.owner.binary('add', self, other)
    def __radd__(self, other): return self.owner.binary('add', other, self)
    def __mul__(self, other): return self.owner.binary('mul', self, other)
    def __rmul__(self, other): return self.owner.binary('mul', other, self)
    def __truediv__(self, other): return self.owner.binary('div', self, other)
    def __rtruediv__(self, other): return self.owner.binary('div', other, self)
    def __neg__(self): return self * -1
    def __sub__(self, other):
        other = self.owner.constant(other)
        return self.owner.constant(0) if self == other else self + -other
    def __rsub__(self, other): return self.owner.constant(other) - self
    def __pow__(self, exponent):
        if not isinstance(exponent, int): raise TypeError('only integer exponents are compiled')
        if exponent == 0: return self.owner.constant(1)
        if exponent == 1: return self
        if self.value is not None: return self.owner.constant(self.value**exponent)
        return self.owner.node('pow', self.key(), exponent)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--label-node',type=int,required=True,
                        help='Exact M129 inner-label reconstruction point, from 1 through 69.')
    parser.add_argument('--shift',type=int,required=True,
                        help='Actual E-shift contribution to save, from 0 through 13.')
    args=parser.parse_args()
    if not 1 <= args.label_node <= 69: parser.error('label-node must be between 1 and 69')
    if not 0 <= args.shift <= 13: parser.error('shift must be between 0 and 13')
    output=OUT/f'label_{args.label_node:02d}'/f'shift_{args.shift:02d}'
    output.mkdir(parents=True, exist_ok=True)
    raw_path = ROOT / 'out/qholo/8_11_ahat.json'
    if hashlib.sha256(raw_path.read_bytes()).hexdigest() != RAW_SHA:
        raise ValueError('the stored operator changed')
    seeds_path = ROOT / 'out/ladder/8_11_cjones.json'
    seeds_data = json.loads(seeds_path.read_text())
    if seeds_data['word'] != [2,2,-1,2,2,-1,-1,2]:
        raise ValueError('the seed braid differs from the Lean source')
    seeds = [seeds_data['values'][str(i)]['J_normalised_q'] for i in range(1,14)]
    if not all(re.fullmatch(r'[0-9q+*^\s-]+', value) for value in seeds):
        raise ValueError('unexpected seed polynomial syntax')
    graph = Arithmetic()
    q, z = (graph.atom(name) for name in ('q','z'))
    h = graph.constant(-args.label_node)
    actual = [graph.atom(f'knownFactor[[{r+1}]]*heldActual[{r+1}]')
              if r==args.shift else 0 for r in range(14)]
    print(json.dumps({'phase':'compile_explicit_source_rows','operator_sha256':RAW_SHA}),flush=True)
    interior = whole_target_interior(q,z,h,actual)
    # The H-independent boundary is a separate calculation. It must not be
    # rebuilt in each of the 69 inner-label reconstruction batches.
    boundary = []
    inputs = [raw_path,seeds_path,
              ROOT/'out/qholo/811_direct_symbolic/factored_coefficients.wl',
              ROOT/'lean/JonesRec/Holonomic/ChannelNetwork811.lean',
              Path(__file__),Path(__file__).with_name('certificate_811_spectral_normalform.py'),
              Path(__file__).with_name('certificate_811_manual_source12.py')]
    manifest = dict(inputs={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
                    seed_count=13,arithmetic_nodes=len(graph.nodes),
                    symbolic_parameters=['q','z=q^s'],
                    inner_label_value=-args.label_node,
                    actual_operator_shift=args.shift,
                    coefficient_representation='explicit binomial prefactor times bound actual polynomial core',
                    reconstruction_bound='M129: known denominator; numerator degree at most 68',
                    sampled_parameters=False,annihilation_proved=False,
                    source_theorem='ChannelNetwork811.jones_channel_source',
                    target='L(n)=explicitH(n), with M124 giving the induction-step difference')
    (output/'inputs.json').write_text(json.dumps(manifest,indent=2)+'\n')
    program = output/'explicit_rows.wl'
    quote = json.dumps
    with program.open('w') as stream:
        stream.write('$HistoryLength=0; Clear[q,z,h,t]; start=AbsoluteTime[];\n')
        stream.write('phase[name_,fields_:<||>]:=Print[ExportString[Join[<|"phase"->name,"seconds"->(AbsoluteTime[]-start)|>,fields],"RawJSON"]];\n')
        stream.write(f'out={quote(str(output))};\n')
        stream.write(f'Get[{quote(str(ROOT/"aj/bench/certificate_811_direct_symbolic.wl"))}];\n')
        stream.write(f'Get[{quote(str(ROOT/"out/qholo/811_direct_symbolic/factored_coefficients.wl"))}];\n')
        stream.write('actualA=Table[factoredCoefficient[r,q,z],{r,0,13}];\n')
        stream.write('actualCore=Map[If[Head[#]===Times,Last[SortBy[List@@#,LeafCount]],#]&,actualA]; knownFactor=actualA/actualCore;\n')
        stream.write('If[!And@@MapThread[SameQ,{knownFactor*actualCore,actualA}],Print["coefficient decomposition failed"];Exit[4]];\n')
        stream.write('heldCoefficients=Array[heldActual,14]; actualCoefficientRules=Thread[heldCoefficients->actualCore];\n')
        stream.write('seedValues={'+','.join('('+value+')' for value in seeds)+'};\n')
        stream.write('explicitH[n_Integer]/;0<=n<13:=(seedValues[[n+1]]/.q->v^(-2));\n')
        stream.write('explicitH[n_Integer]/;n>=13:=explicitH[n]=-(Sum[(actualA[[r+1]]/.{q->v^(-2),z->v^(-2(n-13))})*explicitH[n-13+r],{r,0,12}])/(actualA[[14]]/.{q->v^(-2),z->v^(-2(n-13))});\n')
        stream.write('explicitL[n_]:=sourceExpression[v,n];\n')
        stream.write('phase["explicit_operator_and_thirteen_seeds_loaded"];\n')
        graph.emit(stream,interior+boundary)
        refs = lambda row:'{'+','.join(graph.reference(graph.constant(x).key()) for x in row)+'}'
        stream.write('interior='+refs(interior)+';\n')
        stream.write('Put[{interior,actualCoefficientRules},FileNameJoin[{out,"actual_row_with_bound_coefficients.wl"}]];\n')
        stream.write('Clear[t]; phase["explicit_source_rows_assembled"];\n')
        stream.write('Do[phase["interior_coordinate_started",<|"coordinate"->i|>]; value=Cancel[Together[interior[[i]]/.actualCoefficientRules]]; Put[value,FileNameJoin[{out,"interior_"<>ToString[i]<>".wl"}]]; phase["interior_coordinate_saved",<|"coordinate"->i,"zero"->SameQ[value,0],"leaves"->LeafCount[value]|>],{i,42}];\n')
        stream.write('phase["explicit_comparison_reconstruction_point_saved",<|"annihilation_proved"->False|>]; Exit[0];\n')
    print(json.dumps({'phase':'launch_mathematica','arithmetic_nodes':len(graph.nodes),'program':str(program)}),flush=True)
    os.execvp('wolframscript',['wolframscript','-file',str(program)])


if __name__ == '__main__':
    main()
