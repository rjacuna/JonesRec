"""Bounded current239-bank chart extraction and unexpanded coefficient circuit.

A regular sampled minor selects elimination pivots. Literal QQ(v,N) bank
entries and shared physical readout addresses define scalar coefficient DAGs;
sampled nonzero pivots do not certify their all-index regularity. Complete
1319-coordinate characteristic-zero replay remains a separate obligation.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT/'out/holonomic_source/parallel_811'
sys.path[:0] = [str(ROOT/'aj'), str(ROOT/'aj/bench')]
from sage.all import GF, matrix, vector
from streaming_sage_pickle import load

RAW_SHA = '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41'


def pin(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            digest.update(block)
    return dict(path=str(path.relative_to(ROOT)), sha256=digest.hexdigest(), bytes=path.stat().st_size)


class BudgetStop(Exception):
    pass


class Circuit:
    def __init__(self, limit, start):
        self.nodes = []
        self.cache = {}
        self.limit = limit
        self.start = start
        self.zero = self.node('integer', value=0)
        self.one = self.node('integer', value=1)
        self.minus_one = self.node('integer', value=-1)
        self.guards = []

    def node(self, op, **fields):
        payload = dict(op=op, **fields)
        key = json.dumps(payload, sort_keys=True, separators=(',', ':'))
        if key not in self.cache:
            if len(self.nodes) >= self.limit or time.perf_counter()-self.start > 180:
                raise BudgetStop('bounded circuit budget exhausted')
            self.cache[key] = len(self.nodes)
            self.nodes.append(payload)
        return self.cache[key]

    def add(self, a, b):
        if a == self.zero: return b
        if b == self.zero: return a
        return self.node('add', left=min(a,b), right=max(a,b))

    def mul(self, a, b):
        if a == self.zero or b == self.zero: return self.zero
        if a == self.one: return b
        if b == self.one: return a
        return self.node('mul', left=min(a,b), right=max(a,b))

    def sub(self, a, b):
        if a == b: return self.zero
        return self.add(a, self.mul(self.minus_one, b))

    def inverse(self, a):
        if a == self.one: return self.one
        result = self.node('inverse', input=a)
        self.guards.append(a)
        return result

    def total(self, values):
        result = self.zero
        for value in values: result = self.add(result,value)
        return result


def eliminate(dag, rows, rhs, samples, rhs_samples):
    """Sparse Gaussian solve. Samples choose pivots only, never erase entries."""
    size = len(rows)
    width = len(rhs[0])
    guards = []
    permutations = []
    for column in range(size):
        selected = next((j for j in range(column,size) if samples[j][column]),None)
        if selected is None: raise ArithmeticError('sampled pivot is singular')
        rows[column],rows[selected] = rows[selected],rows[column]
        rhs[column],rhs[selected] = rhs[selected],rhs[column]
        samples[column],samples[selected] = samples[selected],samples[column]
        rhs_samples[column],rhs_samples[selected] = rhs_samples[selected],rhs_samples[column]
        permutations.append(selected)
        pivot = rows[column][column]
        inverse = dag.inverse(pivot)
        guards.append(dict(column=column, expression=pivot, sampled_value=int(samples[column][column])))
        for row in range(column+1,size):
            entry = rows[row].pop(column,dag.zero)
            sample_factor = samples[row][column]/samples[column][column]
            samples[row] = [a-sample_factor*b for a,b in zip(samples[row],samples[column])]
            rhs_samples[row] = [a-sample_factor*b for a,b in zip(rhs_samples[row],rhs_samples[column])]
            if entry == dag.zero: continue
            factor = dag.mul(entry,inverse)
            for k,value in rows[column].items():
                if k <= column: continue
                rows[row][k] = dag.sub(rows[row].get(k,dag.zero),dag.mul(factor,value))
                if rows[row][k] == dag.zero: del rows[row][k]
            rhs[row] = [dag.sub(a,dag.mul(factor,b)) for a,b in zip(rhs[row],rhs[column])]
        if column % 32 == 0:
            print(json.dumps(dict(stage='chart_elimination',size=size,column=column,nodes=len(dag.nodes))),flush=True)
    solution = [[dag.zero]*width for _ in range(size)]
    for row in reversed(range(size)):
        inverse = dag.inverse(rows[row][row])
        for k in range(width):
            tail = dag.total(dag.mul(value,solution[j][k]) for j,value in rows[row].items() if j>row)
            solution[row][k] = dag.mul(dag.sub(rhs[row][k],tail),inverse)
    return solution,guards,permutations


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--node-limit',type=int,default=300000)
    args = ap.parse_args()
    started = time.perf_counter()
    prefix = OUT/'skein_811_current239_chart'
    fixturepath = prefix.with_name(prefix.name+'_fiber.json')
    circuitpath = prefix.with_name(prefix.name+'_circuit.json.gz')
    if fixturepath.exists() or circuitpath.exists(): raise ValueError('preserve immutable chart')
    sourcepath = OUT/'actual_raw9_symbolic_source_projection_minor_char0.sobj'
    sourcepin = pin(sourcepath)
    saved = load(str(sourcepath))
    Bchar = saved['selected_rows']
    columns = list(saved['report']['pivot_columns'])
    if Bchar.nrows()!=239 or Bchar.ncols()!=1319 or len(columns)!=239:
        raise ArithmeticError('current bank layout changed')
    fp = GF(1000003); v=fp(4); N=fp(16)
    def sample(f):
        denominator=f.denominator().change_ring(fp)(v,N)
        if not denominator: raise ArithmeticError('source denominator singular')
        return fp(f.numerator().change_ring(fp)(v,N))/denominator
    B = matrix(fp,239,1319,{key:sample(value) for key,value in Bchar.dict().items()})
    minor = B.matrix_from_columns(columns)
    if not minor.determinant(): raise ArithmeticError('current239 minor singular')
    W=[vector(fp,1319)];W[0][0]=1
    physical_inputs=[]
    for offset in range(1,23):
        path=OUT/('actual_raw9_physical_pullback_symbolic_N_v4'+('' if offset==1 else '_offset'+str(offset))+'.sobj')
        row=load(str(path))['row']
        sampled=[]
        for f in row:
            den=f.denominator()(N)
            if not den: raise ArithmeticError('physical denominator singular')
            sampled.append(fp(f.numerator()(N))/den)
        W.append(vector(fp,sampled));physical_inputs.append(pin(path))
    rawpath=ROOT/'out/qholo/8_11_ahat.json';rawpin=pin(rawpath)
    if rawpin['sha256']!=RAW_SHA: raise ArithmeticError('raw target changed')
    literal=json.loads(rawpath.read_text())['coefficients']
    exponent_values={e:v**(-2*e) for _,_,e,_ in literal}
    grouped=[{} for _ in range(14)]
    for d,j,e,c in literal: grouped[d][j]=grouped[d].get(j,fp(0))+fp(c)*exponent_values[e]
    weights=[];U=[]
    for i in range(10):
        color=v**i*N
        wi=[sum((c*color**(-2*j) for j,c in group.items()),fp(0)) for group in grouped]
        weights.append(wi)
        U.append(sum((a*W[i+d] for d,a in enumerate(wi)),vector(fp,1319)))
    U=matrix(fp,U)
    beta=U.matrix_from_columns(columns)*minor.inverse()
    P=U-beta*B
    quotient_columns=list(P[:9].pivots())
    if len(quotient_columns)!=9 or P.rank()!=9:
        raise ArithmeticError('current-bank sampled closure rank changed')
    target_minor=P[:9].matrix_from_columns(quotient_columns)
    a=vector(fp,[P[9,j] for j in quotient_columns])*target_minor.inverse()
    ell=beta.row(9)-a*beta[:9]
    if U.row(9)!=a*U[:9]+ell*B: raise ArithmeticError('full sampled1319 closure fails')
    fixture=dict(schema='811.current239.chart.fiber.v1',prime=1000003,v=4,N=16,
        source=sourcepin,raw_operator=rawpin,physical_inputs=physical_inputs,
        source_rows=239,source_pivot_columns=columns,quotient_pivot_columns=quotient_columns,
        combined_chart_rows=248,combined_chart_columns=columns+quotient_columns,
        source_minor_determinant=int(minor.determinant()),target_minor_determinant=int(target_minor.determinant()),
        quotient_minor=[[int(z) for z in row] for row in target_minor],
        target_weights=[int(z) for z in a],source_weights=[int(z) for z in ell],
        raw_rows=[[[j,int(z)] for j,z in enumerate(row) if z] for row in U],
        source_basis_rows=[[[j,int(z)] for j,z in enumerate(row) if z] for row in B],
        full_coordinate_checks=1319,characteristic_zero=False,ann_all_proved=False)
    fixturepath.write_text(json.dumps(fixture,separators=(',',':'))+'\n')
    print(json.dumps(dict(stage='current239_fiber_chart_retained',columns=quotient_columns,seconds=time.perf_counter()-started)),flush=True)
    dag=Circuit(args.node_limit,started)
    source_entries={key:dag.node('source_bank_scalar',row=key[0],column=key[1],input_sha256=sourcepin['sha256'],sample=int(B[key])) for key in Bchar.dict()}
    def bank(row,col): return source_entries.get((row,col),dag.zero)
    def readout(step,col):
        if step==0: return dag.one if col==0 else dag.zero
        return dag.node('physical_coordinate',physical_offset=step,coordinate=col,sample=int(W[step][col]))
    weightnodes=[[dag.node('raw_shifted_coefficient',target_offset=i,order=d,input_sha256=RAW_SHA,sample=int(weights[i][d])) for d in range(14)] for i in range(10)]
    targets={}
    def target(i,col):
        key=i,col
        if key not in targets: targets[key]=dag.total(dag.mul(weightnodes[i][d],readout(i+d,col)) for d in range(14))
        return targets[key]
    try:
        rows=[{j:bank(j,col) for j in range(239) if bank(j,col)!=dag.zero} for col in columns]
        rhs=[[target(i,col) for i in range(10)] for col in columns]
        samples=[list(row) for row in minor.transpose()]
        rhs_samples=[list(row) for row in U.matrix_from_columns(columns).transpose()]
        bnodes,sourceguards,sourceperm=eliminate(dag,rows,rhs,samples,rhs_samples)
        projected=[[dag.sub(target(i,col),dag.total(dag.mul(bnodes[j][i],bank(j,col)) for j in range(239))) for i in range(10)] for col in quotient_columns]
        rows=[{j:projected[r][j] for j in range(9)} for r in range(9)]
        rhs=[[projected[r][9]] for r in range(9)]
        samples=[list(row) for row in target_minor.transpose()]
        rhs_samples=[[P[9,col]] for col in quotient_columns]
        anodes,chartguards,chartperm=eliminate(dag,rows,rhs,samples,rhs_samples)
        anodes=[row[0] for row in anodes]
        ellnodes=[dag.sub(bnodes[j][9],dag.total(dag.mul(anodes[i],bnodes[j][i]) for i in range(9))) for j in range(239)]
        completed=True;failure=None
    except BudgetStop as error:
        completed=False;failure=str(error);anodes=[];ellnodes=[];sourceguards=[];chartguards=[];sourceperm=[];chartperm=[]
    report=dict(schema='811.current239.chart.coefficient.circuit.v1',fixture=pin(fixturepath),source=sourcepin,
        raw_operator=rawpin,nodes=len(dag.nodes),coefficient_circuit_completed=completed,budget_stop=failure,
        a_coefficients=anodes,ell_coefficients=ellnodes,source_pivot_guards=sourceguards,target_pivot_guards=chartguards,
        source_row_permutation=sourceperm,target_row_permutation=chartperm,
        source_rows=239,target_rows=9,combined_chart_rows=248,
        physical_offsets=list(range(23)),sampled_nonzero_pivots_only=True,
        generic_pivot_guards_proved=False,source_reduce_backend_complete=False,
        all1319_generic_residual_coordinates_replayed=False,generic_support_width_bound=None,
        chart_unresolved_coefficients_replaced_by_literal_circuits=completed,
        kernel_checked=False,ann_all_proved=False,seconds=time.perf_counter()-started)
    with gzip.open(circuitpath,'wt') as stream: json.dump(dict(report=report,nodes=dag.nodes),stream,separators=(',',':'))
    prefix.with_name(prefix.name+'_report.json').write_text(json.dumps(dict(report,circuit=pin(circuitpath)),indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ['a_coefficients','ell_coefficients','source_pivot_guards','target_pivot_guards','source_row_permutation','target_row_permutation']}),flush=True)


if __name__=='__main__':main()
