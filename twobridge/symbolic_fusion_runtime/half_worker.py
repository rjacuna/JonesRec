"""Independent tangle half task, isolated store; returns a path, never Sage maps."""
from pathlib import Path

def evaluate(payload):
    side,half,events,reverse,root,pin,interval,reserve,ceiling=payload
    import run as R
    import checkpoints as CP
    import time
    from kernels import EventPool
    R.START=time.monotonic();R.PEAK=0;R.RESERVE=reserve;R.CEILING=ceiling;R.INTERVAL=interval
    R.STORE=CP.Store(Path(root),pin);R.POOL=EventPool(1);CP.STOP=False;CP.REQUEST=False
    try:R.contract(side,events,half,reverse)
    finally:R.POOL.close();R.STORE.close()
    return str(root)
