"""Exact small right solves, normalizing scalar units after each operation.

No inverse is constructed. An independent substitution checks every output.
"""
from sage.all import vector
from monic_fraction_units import normalize_fraction_units as norm


def right_solve(target, coefficients):
    n = coefficients.nrows()
    if coefficients.ncols() != n or len(target) != n:
        raise ValueError('expected a square right solve')
    F = coefficients.base_ring()
    # Solve the transposed system coefficients^T * answer = target.
    rows = [[norm(coefficients[j,i]) for j in range(n)] + [norm(F(target[i]))]
            for i in range(n)]
    for column in range(n):
        pivot = next((i for i in range(column,n) if rows[i][column]), None)
        if pivot is None:
            raise ArithmeticError('singular exact coefficient matrix')
        rows[column],rows[pivot] = rows[pivot],rows[column]
        scale = rows[column][column]
        rows[column] = [norm(x/scale) for x in rows[column]]
        for i in range(n):
            if i == column:
                continue
            scale = rows[i][column]
            if scale:
                rows[i] = [norm(x-scale*y) for x,y in zip(rows[i],rows[column])]
    answer = vector(F,[row[-1] for row in rows])
    for j in range(n):
        value = F.zero()
        for i in range(n):
            value = norm(value+answer[i]*coefficients[i,j])
        if norm(value-F(target[j])):
            raise ArithmeticError('independent exact right-solve substitution failed')
    return answer



class NormalizedRowAction:
    """Sparse scalar row products with monic coefficient accumulation."""
    def __init__(self, field):self.field=field

    def __call__(self,row,coefficients):
        if row.base_ring()!=self.field or coefficients.base_ring()!=self.field:
            raise ValueError('scalar row action coefficient field differs')
        if len(row)!=coefficients.nrows():raise ValueError('row action dimensions differ')
        result=[self.field.zero() for _ in range(coefficients.ncols())]
        normalized=[norm(x) for x in row]
        for (i,j),c in coefficients.dict().items():
            if normalized[i] and c:result[j]=norm(result[j]+normalized[i]*norm(c))
        return vector(self.field,result)

    def combine(self,left,right,subtract=False):
        if len(left)!=len(right):raise ValueError('row combination dimensions differ')
        sign=-1 if subtract else 1
        return vector(self.field,[norm(a+sign*b) for a,b in zip(left,right)])

    def equal(self,left,right):
        return len(left)==len(right) and all(not norm(a-b) for a,b in zip(left,right))


def self_test():
    from sage.all import QQ, PolynomialRing, matrix
    P=PolynomialRing(QQ,['v','N']);F=P.fraction_field();v,N=map(F,P.gens())
    huge=10**200
    B=matrix(F,[[0,(huge*(v+N))/(huge*(v*N+1)),1],
        [v/(N+1),1,0],[1,0,N/(v+1)]])
    expected=vector(F,[(v+N)/(v-N),1/(N+1),v/(v*N+1)])
    target=expected*B
    action=NormalizedRowAction(F)
    assert action(expected,B)==target
    assert action(vector(F,3),B)==vector(F,3)
    assert action.combine(expected,expected)==2*expected
    assert action.equal(expected,expected) and not action.equal(expected,expected+vector(F,[1,0,0]))
    answer=right_solve(target,B)
    assert answer==expected
    assert all(x.denominator().leading_coefficient()==1 for x in answer)
    assert right_solve(vector(F,[]),matrix(F,0,0))==vector(F,[])
    try:right_solve(vector(F,[1,2]),matrix(F,[[1,2],[2,4]]))
    except ArithmeticError:pass
    else:raise AssertionError('singular solve accepted')
    changed=target.copy() if hasattr(target,'copy') else vector(F,list(target))
    changed[0]+=1
    assert right_solve(changed,B)!=answer
    print({'normalized_right_solve':True,'singular_rejections':1,'mutations_rejected':1})


if __name__=='__main__':self_test()
