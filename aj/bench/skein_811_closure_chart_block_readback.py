"""Independent typed chart replay at the explicitly retained current239 fiber.

Uses normalized pivot rows, unlike the producer's unnormalized shear solver.
No QQ(v,N) closure/guard/source-binding claim is inferred from this replay.
"""
import argparse
import copy
import hashlib
import json
from pathlib import Path
import time

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'


def dense(rows,width,p):
    result=[]
    for row in rows:
        v=[0]*width
        for j,c in row:
            if type(j) is not int or not 0<=j<width or type(c) is not int:raise ArithmeticError('bad fiber coordinate')
            v[j]=c%p
        result.append(v)
    return result


def shape(matrix):
    if type(matrix) is not list or not matrix or any(type(row) is not list for row in matrix):raise ArithmeticError('invalid matrix')
    n=len(matrix[0])
    if any(len(row)!=n for row in matrix):raise ArithmeticError('ragged matrix')
    return len(matrix),n


def product(a,b,p):
    m,n=shape(a);k,l=shape(b)
    if n!=k:raise ArithmeticError('bad product dimension')
    result=[[0]*l for _ in range(m)]
    for i,row in enumerate(a):
        for j,value in enumerate(row):
            if value:
                result[i]=[(x+value*y)%p for x,y in zip(result[i],b[j])]
    return result


def solve(program,a,b,p):
    if program.get('schema')!='exact.field.gaussian.row.program.v1' or program.get('each_original_pivot_guard_required') is not True or program.get('no_sample_zero_elimination') is not True:
        raise ArithmeticError('invalid exact solve semantics')
    n,m=shape(a);r,width=shape(b)
    if n!=m or r!=n or type(program['rows']) is not int or type(program['rhs_columns']) is not int or program['rows']!=n or program['rhs_columns']!=width:
        raise ArithmeticError('bad solve shape')
    work=[list(row)+list(rhs) for row,rhs in zip(a,b)]
    if len(program['stages'])!=n:raise ArithmeticError('missing stages')
    for col,stage in enumerate(program['stages']):
        swap=stage['swap_row'];pivot=stage['sampled_pivot']
        if stage['op']!='forward_shear_stage' or type(stage['column']) is not int or stage['column']!=col or type(swap) is not int or not col<=swap<n or type(pivot) is not int:
            raise ArithmeticError('bad solve stage')
        if stage.get('factor')!='state[row,column]/state[column,column]' or stage.get('update')!='state[row,k]-factor*state[column,k] for every k>column; set column to0':
            raise ArithmeticError('changed shear semantics')
        expected=list(range(col+1,n))
        if stage['rows_below']!=expected or any(type(x) is not int for x in stage['rows_below']):raise ArithmeticError('missing row shear')
        work[col],work[swap]=work[swap],work[col]
        if work[col][col]%p!=pivot or not pivot:raise ArithmeticError('pivot guard witness differs')
        inverse=pow(pivot,-1,p)
        work[col]=[value*inverse%p for value in work[col]]
        for row in expected:
            factor=work[row][col]
            work[row]=[(x-factor*y)%p for x,y in zip(work[row],work[col])]
    if program['backsolve'].get('expression')!='(rhs[row,j]-sum(k>row,state[row,k]*solution[k,j]))/state[row,row]':
        raise ArithmeticError('changed backsolve semantics')
    order=program['backsolve']['row_order']
    if program['backsolve']['op']!='upper_backsolve' or order!=list(reversed(range(n))) or any(type(x) is not int for x in order):raise ArithmeticError('bad reverse solve')
    for row in order:
        for previous in range(row):
            factor=work[previous][row]
            work[previous]=[(x-factor*y)%p for x,y in zip(work[previous],work[row])]
    result=[row[n:] for row in work]
    if product(a,result,p)!=b:raise ArithmeticError('original solve relation fails')
    return result


def replay(circuit,fiber):
    nodes=circuit['nodes'];p=fiber['prime'];values=[]
    if type(nodes) is not list:raise ArithmeticError('nodes must be a list')
    B=dense(fiber['source_basis_rows'],1319,p);U=dense(fiber['raw_rows'],1319,p)
    for index,node in enumerate(nodes):
        if type(node) is not dict or type(node.get('op')) is not str:raise ArithmeticError('malformed node')
        def prior(k):
            if type(k) is not int or not 0<=k<index:raise ArithmeticError('bad prior reference')
            return values[k]
        op=node['op']
        if op=='literal_source_bank':
            if node['input']!=fiber['source'] or node['rows']!=239 or node['columns']!=1319:raise ArithmeticError('wrong bank')
            value=B
        elif op=='raw_target_rows':
            if node['raw_operator']!=fiber['raw_operator'] or node['rows']!=10 or node['columns']!=1319:raise ArithmeticError('wrong raw target')
            value=U
        elif op=='row_view':
            a=prior(node['input']);m,n=shape(a)
            if type(node['rows']) is not list or any(type(j) is not int or not 0<=j<m for j in node['rows']):raise ArithmeticError('bad row address')
            value=[list(a[j]) for j in node['rows']]
        elif op=='column_view':
            a=prior(node['input']);m,n=shape(a)
            if type(node['columns']) is not list or any(type(j) is not int or not 0<=j<n for j in node['columns']):raise ArithmeticError('bad column address')
            value=[[row[j] for j in node['columns']] for row in a]
        elif op=='transpose':value=list(map(list,zip(*prior(node['input']))))
        elif op=='matrix_mul':value=product(prior(node['left']),prior(node['right']),p)
        elif op=='matrix_sub':
            a,b=prior(node['left']),prior(node['right'])
            if shape(a)!=shape(b):raise ArithmeticError('bad subtraction shape')
            value=[[(x-y)%p for x,y in zip(ra,rb)] for ra,rb in zip(a,b)]
        elif op=='gaussian_program':value=solve(node['program'],prior(node['matrix']),prior(node['rhs']),p)
        else:raise ArithmeticError('unknown operation')
        values.append(value)
    outputs=circuit['outputs']
    def final(k):
        if type(k) is not int or not 0<=k<len(values):raise ArithmeticError('bad output reference')
        return values[k]
    a,ell=final(outputs['a']),final(outputs['ell'])
    if shape(a)!=(1,9) or shape(ell)!=(1,239) or a[0]!=fiber['target_weights'] or ell[0]!=fiber['source_weights']:
        raise ArithmeticError('literal chart coefficients differ')
    left,right=product(a,U[:9],p),product(ell,B,p)
    if [[(x+y)%p for x,y in zip(left[0],right[0])]]!=[U[9]]:raise ArithmeticError('full1319 closure fails')
    return a,ell


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--input',type=Path,default=OUT/'skein_811_current239_chart_block_circuit.json')
    ap.add_argument('--output',type=Path,default=OUT/'skein_811_current239_chart_block_readback.json')
    args=ap.parse_args();start=time.perf_counter()
    if args.output.exists():raise ValueError('preserve immutable replay')
    c=json.loads(args.input.read_text());fiberpath=ROOT/c['fixture']['path']
    if hashlib.sha256(fiberpath.read_bytes()).hexdigest()!=c['fixture']['sha256']:raise ArithmeticError('fiber changed')
    f=json.loads(fiberpath.read_text());replay(c,f)
    mutations=[]
    change=copy.deepcopy(c);change['nodes'][13]['rows']=[8];mutations.append(change)
    change=copy.deepcopy(c);change['outputs']['a']=21;mutations.append(change)
    change=copy.deepcopy(c);change['nodes'][16]['program']['stages'][0]['sampled_pivot']+=1;mutations.append(change)
    change=copy.deepcopy(c);change['nodes'][6]['program']['stages'][0]['rows_below']=[];mutations.append(change)
    for field in ['factor','update']:
        change=copy.deepcopy(c);change['nodes'][6]['program']['stages'][0][field]='different';mutations.append(change)
    change=copy.deepcopy(c);change['nodes'][6]['program']['backsolve']['expression']='different';mutations.append(change)
    for field in ['schema','each_original_pivot_guard_required','no_sample_zero_elimination']:
        change=copy.deepcopy(c);change['nodes'][6]['program'][field]=None;mutations.append(change)
    malformed=[]
    for node,field in [(2,'input'),(8,'left'),(20,'input')]:
        change=copy.deepcopy(c);change['nodes'][node][field]=True;malformed.append(change)
    change=copy.deepcopy(c);change['outputs']['a']=True;malformed.append(change)
    change=copy.deepcopy(c);change['nodes'][16]['program']['stages'][0]['swap_row']=True;malformed.append(change)
    change=copy.deepcopy(c);change['nodes'][16]['program']['stages'][0]['sampled_pivot']=True;malformed.append(change)
    for changed in mutations+malformed:
        try:replay(changed,f)
        except ArithmeticError:pass
        else:raise ArithmeticError('malformed/mutated chart accepted')
    report=dict(schema='811.current239.chart.block.independent.replay.v1',input_sha256=hashlib.sha256(args.input.read_bytes()).hexdigest(),
        sample_prime=f['prime'],sample_v=f['v'],sample_N=f['N'],source_bank_rows=239,
        source_solve_coordinates=2390,target_solve_coordinates=9,full_closure_coordinates=1319,
        mutations_rejected=len(mutations),malformed_inputs_rejected=len(malformed),
        normalized_pivot_algorithm_independent=True,characteristic_zero=False,
        kernel_checked=False,generic_pivot_guards_proved=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    args.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
