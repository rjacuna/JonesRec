"""Separate opt-in actual color174=87x2 action with its audited shared leaf.

No production caller is changed. Binding checks every original2x2 block and
the full zero support before caching. Unrelated matrices retain Bulk fallback.
"""
import json,time
from sage.all import vector
from tensor174_rational_matrix_action import Tensor174RowAction
from consuming_flat_rows import restore_tensor_into

class Color174RowAction(Tensor174RowAction):
    def __init__(self,nested,color_matrix,trace=False):
        super().__init__(nested,color_matrix,trace=trace)
        v,N,Z=map(self.G,self.flat_polynomials.gens())
        self.R=self.normalize_flat(-v**14*N**6*(v**6*N**4-1)*(v**4*N**2-Z)/
            ((v**10*N**4-1)*(v**4*N**2*Z-1)))
        self.S=self.R

    def bind_source(self):
        binding=super().bind_source()
        binding.update(matrix_role='actual color174',leaf='actual color [[R,R],[0,1]]')
        return binding

    def __call__(self,row,original):
        if original is not self.source:return super().__call__(row,original)
        if row.base_ring()!=self.K or len(row)!=174:
            raise ValueError('actual color174 row binding differs')
        started=time.perf_counter()
        def report(stage):
            if self.trace:
                print(json.dumps(dict(stage=stage,rows=174,core_rows=87,
                    seconds=time.perf_counter()-started)),flush=True)
        report('color174_action_begin')
        self.bind_source();report('color174_matrix_bound')
        u=[self.to_flat(row[2*i]) for i in range(87)]
        w=[self.to_flat(row[2*i+1]) for i in range(87)]
        report('color174_row_bound')
        a=[self.G.zero() for _ in range(87)];b=[self.G.zero() for _ in range(87)]
        for (i,j),c in self.core.items():
            if u[i]:a[j]=self.normalize_flat(a[j]+u[i]*c)
            if w[i]:b[j]=self.normalize_flat(b[j]+w[i]*c)
        report('color174_core_products')
        del u,w
        def leaf_pair(x,y):
            rx=self.normalize_flat(self.R*x)
            return rx,self.normalize_flat(rx+y)
        report('color174_consuming_restore_begin')
        answer=restore_tensor_into(vector(self.K,174),a,b,leaf_pair,self.from_flat)
        report('color174_leaf_products')
        report('color174_row_restored')
        return answer
