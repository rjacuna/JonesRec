"""Exact verbose matrix readout of the existing block recoupling kernel."""
import generic as G
import tuple_indices as TI
from kernels import EventPool
from sage.all import matrix, diagonal_matrix

def trace_insertion(colors, labels, position, length):
    """Build C diag(chi) C^-1 using kernel traces on the supplied unit columns.

    position/length are exactly the evaluator's block_loop arguments.
    No crossings, changes of cut, or inferred insertion positions are added.
    """
    layout=TI.BlockLayout(colors,position,length)
    labels=tuple(labels);records=[];columns=[]
    pool=EventPool(workers=1)
    try:
        for column,label in enumerate(labels):
            prefix,local,suffix=layout.split(label)
            entries=[((prefix,suffix),{local:G.F(1)})];out={}
            def observe(record):records.append(dict(record,column=column))
            for _,group,_ in pool.fuse_groups(colors,entries,position,length,observer=observe):
                out.update(group)
            columns.append(out)
    finally:pool.close()
    fused_labels=tuple(sorted(set().union(*(set(col) for col in columns))))
    forward=matrix(G.F,[[col.get(label,0) for col in columns] for label in fused_labels])
    if forward.nrows()!=forward.ncols():
        raise ValueError('Input labels must span a complete recoupling block.')
    back=forward.inverse()
    eigenvalues=[-G.power(e+e+2)-1/G.power(e+e+2)
                 for e in (layout.channel(label) for label in fused_labels)]
    diagonal=diagonal_matrix(eigenvalues)
    return dict(colors=colors,labels=labels,block=layout.block,records=records,
                fused_labels=fused_labels,C=back,C_inverse=forward,
                diagonal=diagonal,insertion=back*diagonal*forward)
