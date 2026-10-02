"""Trust-boundary regressions for retained original rational source terms.

The negative test changes only the original source encoding. Normalized
integer fractions and their valid zero certificate remain unchanged.
"""
from __future__ import annotations
import copy
import importlib.util
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
SPEC=importlib.util.spec_from_file_location("quotient_exporter",Path(__file__).with_name("certificate_811_lean_quotient.py"))
EXPORTER=importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(EXPORTER)

def polynomial(coefficient,exponent=0,denominator=1):
    return [[[exponent],str(coefficient),str(denominator)]]

def fixture():
    x=polynomial(1,1);minus_x=polynomial(-1,1);one=polynomial(1)
    return dict(direction="NORM",component=0,denominator=one,integer_clearing_scale="1",
        cleared_integer_polynomials=[x,minus_x],
        terms=[dict(numerator=x,denominator=one),dict(numerator=minus_x,denominator=one)],
        term_integer_scales=["2","8"],original_rational_terms=[
            dict(numerator=polynomial(1,1,2),denominator=polynomial(1,0,2)),
            dict(numerator=polynomial(-1,1,8),denominator=polynomial(1,0,8))])

def compile_case(identity,output,namespace):
    generated=EXPORTER.export(identity,["Q"],"synthetic-source",output,"packed",namespace,True)
    path=Path(generated["path"]).resolve()
    run=subprocess.run(["lake","env","lean",str(path)],cwd=ROOT/"lean",capture_output=True,text=True)
    return run,path.read_text()

def main():
    identity=fixture()
    with tempfile.TemporaryDirectory(prefix="jonesrec-rational-source-") as temporary:
        temporary=Path(temporary)
        ok,text=compile_case(identity,temporary/"valid","JonesRec.Recon.SourceScalingRegression.Valid")
        if ok.returncode:
            raise RuntimeError(ok.stdout+ok.stderr)
        audited=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",ok.stdout)
        if len(audited)!=4 or any(set(re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",axioms))-
            {"propext","Classical.choice","Quot.sound"} for name,axioms in audited):
            raise RuntimeError("Unexpected or missing valid-case axiom audit")
        bad=copy.deepcopy(identity)
        bad["original_rational_terms"][0]["numerator"][0][1]="2"
        rejected,bad_text=compile_case(bad,temporary/"corrupt","JonesRec.Recon.SourceScalingRegression.Corrupt")
        if rejected.returncode==0 or "error:" not in rejected.stdout or "numerator_scaling" not in rejected.stdout:
            raise RuntimeError("Corrupted source encoding was not rejected by the kernel")
        marker="/-! The normalized integer fractions"
        before=text.split(marker)[0].replace(".Valid.",".Case.")
        after=bad_text.split(marker)[0].replace(".Corrupt.",".Case.")
        if before!=after:
            raise RuntimeError("Negative regression accidentally changed normalized algebra")
        invalid=copy.deepcopy(identity);invalid["term_integer_scales"][0]="0"
        try:EXPORTER.export(invalid,["Q"],"synthetic-source",temporary/"invalid","packed")
        except ValueError:pass
        else:raise RuntimeError("Zero normalization scale accepted")
        missing=copy.deepcopy(identity);missing["original_rational_terms"].pop()
        try:EXPORTER.export(missing,["Q"],"synthetic-source",temporary/"missing","packed")
        except ValueError:pass
        else:raise RuntimeError("Incomplete retained source encoding accepted")
    print(json.dumps(dict(valid_scaling_kernel_checked=True,original_only_corruption_rejected=True,
        normalized_algebra_unchanged=True,zero_scale_rejected=True,incomplete_source_rejected=True,
        valid_imported_axiom_audits=4,source_ann_all_proved=False)))

if __name__=="__main__":main()
