"""Compile the implemented SkeinUV bridge and fixtures with an axiom audit."""
from pathlib import Path
import fcntl
from check_character import ordered_sources, compile_sources

if __name__ == '__main__':
    lean = Path(__file__).resolve().parents[1]
    with (lean / '.lake/skeinuv-check.lock').open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        raise SystemExit(compile_sources(
            ordered_sources(['JonesRec.SkeinUV.Examples']),
            memory=2048, timeout=180,
            report=lean / '.lake/skeinuv-check.json', threads=1))
