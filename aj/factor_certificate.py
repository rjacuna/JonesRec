"""Kernel checking for supplied-factor reduction proofs.

This is not the generic annihilator certifier. That route must obtain a
quantitative budget from the sequence presentation and use its finite cutoff.
The former supplied-residual-recurrence candidate exporter was removed.
"""
from pathlib import Path
import subprocess
import tempfile


def check_and_publish(source, destination=None):
    """Publish only after Lean accepts the generated kernel proof."""
    root=Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory(prefix='jr-discovery-cert-') as tmp:
        path=Path(tmp)/'Reduction.lean';path.write_text(source)
        proc=subprocess.run(['lake','env','lean',str(path)],cwd=root/'lean',
                            capture_output=True,text=True)
        log=proc.stdout+proc.stderr
        if proc.returncode or 'sorryAx' in log:
            raise RuntimeError('Lean rejected generated reduction proof:\n'+log)
    if destination is not None:
        destination=Path(destination)
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_text(source)
