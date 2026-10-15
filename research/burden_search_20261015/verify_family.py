"""Compatibility entry point for the tool's production-engine verifier."""
import sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'twobridge'))
from structural_burden import verify_receipt
verify_receipt(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None)
