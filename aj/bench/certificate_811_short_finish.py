#!/usr/bin/env python3
"""Small sufficient certificate family for the final single-index sum.

The family includes (H-1)u+((1-qNH)^-1-(1-qN)^-1)v and the two
quadratic directions derived in M137. It has zero lower endpoint.
A solution must pass the exact row identity modulo the
four proved M136 source relations, and the upper-endpoint identity.
Absence of a solution does not disprove Jones annihilation.
Large solves must run through the repository memory guard.
"""
from fractions import Fraction as F

from certificate_811_spectral_normalform import (
    add,scale,rowmul,eye,matadd,scale_matrix,moment_h_cleared,moment_h_closure,
    moment_k_relations,quotient_moment_row,
)
from certificate_811_second_reduction import evaluate,endpoint_explicit_row


def matrices(q,N,H,C=None):
    """D U = u*Du+v*Dv, after canceling the guaranteed lower zero."""
    C=moment_h_cleared(q,N,H) if C is None else C
    A=q*N
    Du=matadd(scale_matrix(1-H,eye(42)),scale_matrix(-1/(1-q*H),C))
    Dv=matadd(scale_matrix(1/(1-A)-1/(1-A*H),eye(42)),
              scale_matrix(-A/((1-A)*(1-q*H)*(1-q*A*H)),C))
    return Du,Dv


def quadratic_basis(q,N):
    """M137: the two core directions fed by the cubic double-pole block."""
    rows=[[0]*42 for _ in range(2)]
    for beta,row in enumerate(rows):
        row[12+beta]=q**0
        row[18+beta]=q*q*N
    return rows


def quadratic_differences(q,N,H,C=None):
    C=moment_h_cleared(q,N,H) if C is None else C
    return [add(rowmul(row,C),scale(-(H-1)**2,row))
            for row in quadratic_basis(q,N)]


def profile(q,N,H,u,v,quadratic=()):
    out=add(scale(H-1,u),scale(1/(1-q*N*H)-1/(1-q*N),v))
    for coefficient,row in zip(quadratic,quadratic_basis(q,N)):
        out=add(out,scale((H-1)**2*coefficient,row))
    return out


def equations(q,N,reduced,endpoint):
    """M136: twelve H values modulo four proved source relations, plus the top."""
    for node in range(1,13):
        H=-q**0*node
        C=moment_h_cleared(q,N,H)
        Du,Dv=matrices(q,N,H,C)
        Dq=quadratic_differences(q,N,H,C)
        relations=moment_k_relations(q,N,H)
        project=lambda row:quotient_moment_row(q,N,H,row,relations)
        Du,Dv=[project(row) for row in Du],[project(row) for row in Dv]
        Dq=[project(row) for row in Dq]
        rhs=project(evaluate(q,N,H,reduced))
        for column in range(42):
            if column in (2,3,8,9):continue
            yield ('H',node,column),[Du[i][column] for i in range(42)]+[
                Dv[i][column] for i in range(42)]+[row[column] for row in Dq],rhs[column]
    upper_map=[endpoint_explicit_row(q,N,row) for row in eye(42)]
    rhs=endpoint_explicit_row(q,N,endpoint)
    u_scale=N-1
    v_scale=1/(1-q*N*N)-1/(1-q*N)
    quadratic_upper=[endpoint_explicit_row(q,N,row) for row in quadratic_basis(q,N)]
    for j in range(7):
        yield ('upper',j),[u_scale*upper_map[i][j] for i in range(42)]+[
            v_scale*upper_map[i][j] for i in range(42)]+[
            (N-1)**2*row[j] for row in quadratic_upper],-rhs[j]


def sparse_solve(equation_rows,nvars):
    """Incremental exact echelon solve, preserving all overdetermined rows."""
    basis={}
    provenance=[]
    count=0
    exact=lambda x:F(x) if isinstance(x,int) else x
    for label,coefficients,right in equation_rows:
        count+=1
        row={i:exact(x) for i,x in enumerate(coefficients) if x}
        right=exact(right)
        for pivot in sorted(basis):
            factor=row.get(pivot,0)
            if not factor:continue
            known,value=basis[pivot]
            for j,c in known.items():
                new=row.get(j,0)-factor*c
                if new:row[j]=new
                else:row.pop(j,None)
            right-=factor*value
        if not row:
            if right:
                return dict(status='inconsistent',rank=len(basis),rows_checked=count,
                            inconsistent_row=label,pivot_rows=provenance)
            continue
        pivot=min(row)
        divisor=row[pivot]
        row={j:c/divisor for j,c in row.items()}
        basis[pivot]=(row,right/divisor)
        provenance.append(label)
    answer=[F(0)]*nvars
    for pivot in sorted(basis,reverse=True):
        row,right=basis[pivot]
        answer[pivot]=right-sum((c*answer[j] for j,c in row.items() if j!=pivot),0)
    return dict(status='solved',rank=len(basis),rows_checked=count,
                pivot_rows=provenance,solution=answer)


def find_certificate(q,N,reduced,endpoint):
    # The projected family has at most a simple pole at H=N. Its triple
    # coefficient is obtained by projecting at N, where the projector is
    # regular. A double coefficient also depends on the derivative of the
    # projector when a triple pole is present, so do not reject it unprojected.
    triple=reduced['poles'].get(('minus',0,3),[0]*42)
    highest=quotient_moment_row(q,N,N,triple)
    bad={'projected_triple_N':[i for i,c in enumerate(highest) if c]} if any(highest) else {}
    if bad:
        return dict(status='higher_N_poles_remain',coordinates=bad,
                    annihilation_disproved=False)
    result=sparse_solve(equations(q,N,reduced,endpoint),86)
    if result['status']!='solved':
        result['annihilation_disproved']=False
        return result
    answer=result.pop('solution')
    u,v,quadratic=answer[:42],answer[42:84],answer[84:]
    for label,coefficients,rhs in equations(q,N,reduced,endpoint):
        if sum((a*b for a,b in zip(coefficients,answer)),0)!=rhs:
            raise ArithmeticError(('independent linear substitution failed',label))
    for H in (q**0*F(2,7),q**0*F(3,11)):
        delta=add(rowmul(profile(q,N,q*H,u,v,quadratic),moment_h_closure(q,N,H)),
                  scale(-1,profile(q,N,H,u,v,quadratic)))
        error=add(delta,scale(-1,evaluate(q,N,H,reduced)))
        if any(quotient_moment_row(q,N,H,error)):
            raise ArithmeticError('independent short-profile identity failed')
    if any(profile(q,N,q**0,u,v,quadratic)):
        raise ArithmeticError('short profile lost its lower zero')
    if any(endpoint_explicit_row(q,N,add(endpoint,profile(q,N,N,u,v,quadratic)))):
        raise ArithmeticError('short profile failed the actual upper conditions')
    result.update(u=u,v=v,quadratic=quadratic,exact_H_identity_mod_source_relations=True,
                  source_relations='M136 four first-label finite differences',
                  lower_zero=True,upper_conditions=True)
    return result


def audit():
    # Tiny exact systems exercise zero rows, free variables, late pivots,
    # and inconsistency without launching a large symbolic computation.
    rows=[('a',[0,2,1],7),('b',[3,1,0],5),('c',[6,2,0],10)]
    solved=sparse_solve(rows,3)
    assert solved['status']=='solved' and solved['rank']==2
    assert all(sum(F(x)*y for x,y in zip(row,solved['solution']))==right for _,row,right in rows)
    assert sparse_solve(rows+[('d',[6,2,0],11)],3)['status']=='inconsistent'
    assert sparse_solve([('z',[0,0],0)],2)['solution']==[0,0]
    count=0
    for q,N in ((F(1,4),F(1,16)),(F(4,9),F(16,81))):
        u=[F((-1)**i*(i+1),i+2) for i in range(42)]
        v=[F(i+2,i+3) for i in range(42)]
        assert not any(profile(q,N,F(1),u,v))
        for H in (F(2,3),F(5,7)):
            Du,Dv=matrices(q,N,H)
            direct=add(rowmul(profile(q,N,q*H,u,v),moment_h_closure(q,N,H)),
                       scale(-1,profile(q,N,H,u,v)))
            assert direct==add(rowmul(u,Du),rowmul(v,Dv))
            count+=42
    return dict(small_solver_checks=3,short_profile_coordinates=count,
                actual_operator_solved=False,annihilation_proved=False)


if __name__=='__main__':
    import json
    print(json.dumps(audit(),indent=2))
