"""Exact algebra/storage regressions for the changed W9 representation.

No physical readout, sampled rank, or Jones color is produced by this gate.
"""
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'aj/bench'), str(ROOT / 'aj')]
from certificate_811_source_color174_dispatch_gate import main as dispatch
from certificate_811_tensor174_action_gate import selftest as source
from sharded_born_checkpoint import self_test as checkpoint

if __name__ == '__main__':
    dispatch()
    source()
    checkpoint()
