"""Compile current239 closure coefficients as typed row-operation programs.

Avoid scalar Gaussian expansion: each stage retains its exact row shear and
all right-hand sides. All pivot inverses remain explicit guards. The symbolic
coefficients are algorithmic expressions in literal source/readout entries,
not guessed rational functions. Fixed-fiber replay does not prove char0 closure.
"""
import argparse
import hashlib
import json
from pathlib import Path
import time

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
FIBER_SHA='50146d27688fee5c4cce3a4808cad902a08096ee0649d8ce6ebe22f18742d95b'


def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def sparse_rows(rows,width):
    result=[]
    for row in rows:
        value=[0]*width
        for coordinate,entry in row:
            if type(coordinate) is not int or not 0<=coordinate<width or type(entry) is not int:
                raise ArithmeticError('invalid literal fiber')
            value[coordinate]=entry
        result.append(value)
    return result


def multiply(a,b,p):
    return [[sum(x*b[k][j] for k,x in enumerate(row))%p for j in range(len(b[0]))] for row in a]


def subtract(a,b,p):return [[(x-y)%p for x,y in zip(ra,rb)] for ra,rb in zip(a,b)]

def transpose(a):return list(map(list,zip(*a)))


def compile_solve(a,rhs,p):
    size=len(a);width=len(rhs[0]);work=[list(row)+list(right) for row,right in zip(a,rhs)]
    stages=[]
    for column in range(size):
        selected=next((r for r in range(column,size) if work[r][column]%p),None)
        if selected is None:raise ArithmeticError('singular selected chart')
        work[column],work[selected]=work[selected],work[column]
        pivot=work[column][column]%p
        stages.append(dict(op='forward_shear_stage',column=column,swap_row=selected,
            sampled_pivot=pivot,rows_below=list(range(column+1,size)),
            factor='state[row,column]/state[column,column]',
            update='state[row,k]-factor*state[column,k] for every k>column; set column to0'))
        inverse=pow(pivot,-1,p)
        for r in range(column+1,size):
            factor=work[r][column]*inverse%p
            for k in range(column+1,size+width):work[r][k]=(work[r][k]-factor*work[column][k])%p
            work[r][column]=0
    solution=[[0]*width for _ in range(size)]
    for row in reversed(range(size)):
        inverse=pow(work[row][row]%p,-1,p)
        for j in range(width):solution[row][j]=(work[row][size+j]-sum(work[row][k]*solution[k][j] for k in range(row+1,size)))*inverse%p
    if multiply(a,solution,p)!=rhs:raise ArithmeticError('original minor solve replay failed')
    return dict(schema='exact.field.gaussian.row.program.v1',rows=size,rhs_columns=width,
        stages=stages,backsolve=dict(op='upper_backsolve',row_order=list(reversed(range(size))),
            expression='(rhs[row,j]-sum(k>row,state[row,k]*solution[k,j]))/state[row,row]'),
        each_original_pivot_guard_required=True,no_sample_zero_elimination=True),solution


def replay_solve(program,a,rhs,p):
    size=program['rows'];width=program['rhs_columns']
    if type(size) is not int or type(width) is not int or len(a)!=size or len(rhs)!=size:
        raise ArithmeticError('invalid solve dimensions')
    work=[list(row)+list(right) for row,right in zip(a,rhs)]
    if len(program['stages'])!=size:raise ArithmeticError('missing solve stage')
    for expected,stage in enumerate(program['stages']):
        col,swap=stage['column'],stage['swap_row']
        if type(col) is not int or col!=expected or type(swap) is not int or not col<=swap<size:
            raise ArithmeticError('bad solve reference')
        if stage['rows_below']!=list(range(col+1,size)) or any(type(x) is not int for x in stage['rows_below']):
            raise ArithmeticError('missing shear row')
        work[col],work[swap]=work[swap],work[col]
        pivot=work[col][col]%p
        if not pivot or pivot!=stage['sampled_pivot']:raise ArithmeticError('pivot witness differs')
        # Independent formula: simultaneous immutable rows, no in-place factor chain.
        old=[list(row) for row in work]
        for r in range(col+1,size):
            factor=old[r][col]*pow(pivot,-1,p)%p
            work[r]=[(x-factor*y)%p for x,y in zip(old[r],old[col])]
    if program['backsolve']['row_order']!=list(reversed(range(size))):raise ArithmeticError('wrong backsolve order')
    output=[[0]*width for _ in range(size)]
    for row in reversed(range(size)):
        if not work[row][row]%p:raise ArithmeticError('singular backsolve')
        for j in range(width):
            output[row][j]=(work[row][size+j]-sum(work[row][k]*output[k][j] for k in range(row+1,size)))*pow(work[row][row]%p,-1,p)%p
    if multiply(a,output,p)!=rhs:raise ArithmeticError('original matrix rejection')
    return output


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,default=OUT/'skein_811_current239_chart_block_circuit.json')
    args=ap.parse_args();start=time.perf_counter()
    if args.output.exists():raise ValueError('preserve immutable block circuit')
    fiberpath=OUT/'skein_811_current239_chart_fiber.json'
    if digest(fiberpath)!=FIBER_SHA:raise ArithmeticError('current239 fiber changed')
    f=json.loads(fiberpath.read_text());p=f['prime']
    sourcepath=ROOT/f['source']['path']
    if digest(sourcepath)!=f['source']['sha256']:raise ArithmeticError('literal char0 source changed')
    B=sparse_rows(f['source_basis_rows'],1319);U=sparse_rows(f['raw_rows'],1319)
    cols=f['source_pivot_columns'];qc=f['quotient_pivot_columns']
    if len(cols)!=239 or len(qc)!=9 or len(set(cols+qc))!=248:raise ArithmeticError('chart layout changed')
    minor=[[row[j] for j in cols] for row in B]
    rhs=[[row[j] for j in cols] for row in U]
    source_program,transposed_beta=compile_solve(transpose(minor),transpose(rhs),p)
    beta=transpose(transposed_beta)
    if transpose(replay_solve(source_program,transpose(minor),transpose(rhs),p))!=beta:
        raise ArithmeticError('independent bank program differs')
    projected=subtract(U,multiply(beta,B,p),p)
    target_minor=[[row[j] for j in qc] for row in projected[:9]]
    rhs_target=[[projected[9][j]] for j in qc]
    target_program,sol=compile_solve(transpose(target_minor),rhs_target,p)
    a=[row[0] for row in sol]
    if [row[0] for row in replay_solve(target_program,transpose(target_minor),rhs_target,p)]!=a:
        raise ArithmeticError('independent target program differs')
    ell=subtract([beta[9]],multiply([a],beta[:9],p),p)[0]
    recombined=[(x+y)%p for x,y in zip(multiply([a],U[:9],p)[0],multiply([ell],B,p)[0])]
    if recombined!=U[9] or a!=f['target_weights'] or ell!=f['source_weights']:
        raise ArithmeticError('full1319 current-bank closure differs')
    nodes=[
      dict(op='literal_source_bank',input=f['source'],rows=239,columns=1319),
      dict(op='raw_target_rows',rows=10,columns=1319,raw_operator=f['raw_operator'],
           expression='U_i[j]=sum(d=0..13,p_d(v^i*N)*W_(i+d)[j])',physical_source_backend_complete=False),
      dict(op='column_view',input=0,columns=cols),
      dict(op='column_view',input=1,columns=cols),
      dict(op='transpose',input=2),dict(op='transpose',input=3),
      dict(op='gaussian_program',matrix=4,rhs=5,program=source_program),
      dict(op='transpose',input=6),
      dict(op='matrix_mul',left=7,right=0),dict(op='matrix_sub',left=1,right=8),
      dict(op='row_view',input=9,rows=list(range(9))),
      dict(op='column_view',input=10,columns=qc),dict(op='transpose',input=11),
      dict(op='row_view',input=9,rows=[9]),dict(op='column_view',input=13,columns=qc),dict(op='transpose',input=14),
      dict(op='gaussian_program',matrix=12,rhs=15,program=target_program),
      dict(op='transpose',input=16),dict(op='row_view',input=7,rows=list(range(9))),
      dict(op='matrix_mul',left=17,right=18),dict(op='row_view',input=7,rows=[9]),
      dict(op='matrix_sub',left=20,right=19)]
    payload=dict(schema='811.current239.literal.chart.block.circuit.v1',nodes=nodes,
       outputs=dict(a=17,ell=21),a_expressions=[dict(node=17,row=0,column=i) for i in range(9)],
       ell_expressions=[dict(node=21,row=0,column=i) for i in range(239)],
       fixture=dict(path=str(fiberpath.relative_to(ROOT)),sha256=FIBER_SHA),
       report=dict(typed_block_nodes=len(nodes),explicit_row_shear_stages=248,
         source_pivot_guards=239,target_pivot_guards=9,chart_unresolved_coefficients_replaced_by_literal_programs=True,
         scalar_intermediates_expanded=False,sampled_minor_nonzero=True,sampled_full_coordinates_checked=1319,
         source_reduce_backend_complete=False,generic_pivot_guards_proved=False,
         all1319_generic_residual_coordinates_replayed=False,generic_support_width_bound=None,
         kernel_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start),
       obligations=['Bind raw target readout entries to actual shared physical reduction circuits.',
         'Prove every original denominator and all248 pivot guards or use alternative regular charts.',
         'Kernel replay full1319-coordinate residual overQQ(v,N).',
         'Only then compute chart support widths and initial residual window budget.'])
    args.output.write_text(json.dumps(payload,separators=(',',':'))+'\n')
    print(json.dumps(dict(payload['report'],artifact_sha256=digest(args.output))),flush=True)


if __name__=='__main__':main()
