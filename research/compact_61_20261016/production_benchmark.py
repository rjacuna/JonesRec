"""Repeat the kernel comparison using the integrated compact implementation."""
import time
import benchmark as B
import compact_packed as F


def compact_audit(spec, plans):
    frontier=F.initial();work=prep=0
    for plan in plans:
        frontier,row=F.step(frontier,plan)
        work+=row['packed_updates'];prep+=row['template_updates']
    if set(frontier.states)-{b''}:raise ValueError('open compact frontier')
    packed=frontier.polynomials[frontier.states[b'']] if frontier.states else {}
    return B.E.finish(packed,spec),{'packed_updates':work,'template_updates':prep}


if __name__=='__main__':
    # Reuse the identical dataset, trial order, timers, and exact checks.
    B.E.compile_plans=F.plans
    B.E.compact_audit=compact_audit
    B.__file__=__file__
    B.HERE=B.HERE/('production_'+str(time.time_ns()))
    if '--mode' not in B.sys.argv:B.HERE.mkdir()
    B.main()
