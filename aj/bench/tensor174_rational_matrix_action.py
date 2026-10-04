"""Opt-in audited 174=87x2 source action; no production caller is changed.

The exact original matrix is retained. All blocks are checked against the
actual normalized leaf before the core is cached. Other matrices use the
existing bulk flat backend. No source/annihilation claim is made.
"""
import json,time
from sage.all import vector
from bulk_flat_rational_matrix_action import BulkFlatRowAction
from consuming_flat_rows import restore_tensor_into


class Tensor174RowAction(BulkFlatRowAction):
    def __init__(self,nested,source_matrix,trace=False):
        super().__init__(nested,trace=trace)
        if self.U.variable_name()!='Z' or source_matrix.base_ring()!=nested:
            raise ValueError('actual source binding requires QQ(v,N)(Z)')
        if source_matrix.nrows()!=174 or source_matrix.ncols()!=174:
            raise ValueError('actual source binding requires174x174')
        self.source=source_matrix
        self.core=None
        self.binding=None
        v,N,Z=map(self.G,self.flat_polynomials.gens())
        self.R=self.normalize_flat(v**2*N**2/((Z-v**2*N**2)*(v**4*N**2*Z-1)))
        self.S=self.normalize_flat(-v**10*N**6*Z/((v**6*N**4-1)*(v**4*N**2*Z-1)))

    def bind_source(self):
        if self.core is not None:return self.binding
        entries=self.source.dict()
        blocks={(i//2,j//2) for i,j in entries}
        core={};checked=0
        for i,j in sorted(blocks):
            c=self.to_flat(entries.get((2*i+1,2*j+1),0))
            expected=(self.normalize_flat(self.R*c),self.normalize_flat(self.S*c),self.G.zero(),c)
            for a,b,target in [(0,0,expected[0]),(0,1,expected[1]),(1,0,expected[2]),(1,1,expected[3])]:
                actual=self.to_flat(entries.get((2*i+a,2*j+b),0))
                if self.normalize_flat(actual-target):
                    raise ArithmeticError(('actual174 normalizedleaf block differs',i,j,a,b))
                checked+=1
            if c:core[i,j]=c
        # The cached source is immutable, so later calls cannot reuse stale
        # numerical data after an in-place mutation of the original matrix.
        self.source.set_immutable()
        self.core=core
        self.binding=dict(rows=174,core_rows=87,core_nonzeros=len(core),
            nonzero_blocks_checked=len(blocks),block_entries_checked=checked,
            zero_blocks_checked_by_original_support=87*87-len(blocks),
            leaf='actual normalized [[R,S],[0,1]]',
            row_order='original quotient130,lower32,terminal12',
            source_immutable=True,ann_all_proved=False)
        return self.binding

    def __call__(self,row,original):
        if original is not self.source:return super().__call__(row,original)
        if row.base_ring()!=self.K or len(row)!=174:
            raise ValueError('actual174 row binding differs')
        started=time.perf_counter()
        def report(stage):
            if self.trace:
                print(json.dumps(dict(stage=stage,rows=174,core_rows=87,
                    seconds=time.perf_counter()-started)),flush=True)
        report('tensor174_action_begin')
        self.bind_source();report('tensor174_matrix_bound')
        u=[self.to_flat(row[2*i]) for i in range(87)]
        w=[self.to_flat(row[2*i+1]) for i in range(87)]
        report('tensor174_row_bound')
        a=[self.G.zero() for _ in range(87)];b=[self.G.zero() for _ in range(87)]
        for (i,j),c in self.core.items():
            if u[i]:a[j]=self.normalize_flat(a[j]+u[i]*c)
            if w[i]:b[j]=self.normalize_flat(b[j]+w[i]*c)
        report('tensor174_core_products')
        del u,w
        def leaf_pair(x,y):
            return self.normalize_flat(self.R*x),self.normalize_flat(self.S*x+y)
        report('tensor174_consuming_restore_begin')
        answer=restore_tensor_into(vector(self.K,174),a,b,leaf_pair,self.from_flat)
        report('tensor174_leaf_products')
        report('tensor174_row_restored')
        return answer
