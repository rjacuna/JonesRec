"""Reuse the append-only repository store without changing its source manifests."""
import hashlib
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store, digest, canonical


def manifest():
    return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted([p for p in Path(__file__).parent.glob('*') if p.suffix in ('.py','.wl')]+
                            [ROOT/'aj/ore_arithmetic.py',ROOT/'aj/ore_patch.py',
                             ROOT/'twobridge/certify_knot.sage',ROOT/'twobridge/quantum_longitude.py',
                             ROOT/'twobridge/annihilation_checks.py'])}
