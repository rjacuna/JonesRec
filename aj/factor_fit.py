"""Fast untrusted operator-space fitting before exact factor certification.

Run under Sage. No universal residual recurrence is constructed here. A fit is
only a proposal: right-gcd extraction and the pointwise factor backend must
independently check it. This avoids expensive exact Ore dependence work for
spaces already excluded by a small residual matrix.
"""
from sage.all import matrix
from factor_discovery import C, t, _value, _candidate, right_gcd_factor, rectangular_space
from reduce_window import operator
from reduce_search import order
from factor_machine import reduce_pointwise


def fit_space(basis, value, windows):
    basis=[operator(B) for B in basis]
    windows=list(windows)
    if not basis or any(type(n) is not int or n<0 for n in windows) or len(set(windows))!=len(windows):
        raise ValueError('nonempty space and distinct nonnegative windows required')
    cache={}
    def at(n):
        if n not in cache: cache[n]=_value(value(n))
        return cache[n]
    rows=[[sum((C(c)*C(t)**(e+j*n)*at(n+b) for (b,j,e),c in B.items()),C(0))
           for B in basis] for n in windows]
    M=matrix(C,len(rows),len(basis),sum(rows,[]))
    weights=[list(v) for v in M.right_kernel().basis()]
    return dict(status='untrusted_finite_fit',windows=windows,parameter_dimension=len(weights),
                parameter_basis=weights,operators=[_candidate(basis,v) for v in weights],
                residual_matrix=M,values=cache,complete_factor_cover=False)


def reduce_by_fitting(P, value, e_order, q_degree, windows):
    rectangular_space(e_order,q_degree)
    windows=list(windows)
    fits,missing,cache=[],[],{}
    def exact(n):
        if n not in cache: cache[n]=value(n)
        return cache[n]
    def oracle(current):
        try:
            fit=fit_space(rectangular_space(min(e_order,order(current)-1),q_degree),exact,windows)
        except LookupError as exc:
            missing.append(str(exc));return
        fits.append(fit)
        seen=set()
        for G in fit['operators']:
            if not G: continue
            gcd=right_gcd_factor(current,G)
            B=gcd['factor'];key=tuple(sorted(B.items()))
            if order(B)<order(current) and key not in seen:
                seen.add(key);yield gcd['proposal']
    result=reduce_pointwise(P,exact,oracle)
    result.update(fits=fits,complete_factor_cover=False,
                  search_scope=dict(e_order=e_order,q_degree=q_degree,fit_windows=windows,
                                    global_minimality='not_certified'))
    if missing: result.update(status='needs_values',missing=missing[-1])
    return result
