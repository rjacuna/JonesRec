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

def compile_case(identity,output,namespace,balanced_originals=False,
                 original_circuits=False,variables=None,circuit_chunk_nodes=0):
    generated=EXPORTER.export(identity,variables or ["Q"],"synthetic-source",output,"packed",namespace,True,
                              balanced_originals,original_circuits,circuit_chunk_nodes)
    path=Path(generated["path"]).resolve()
    run=subprocess.run(["lake","env","lean",str(path)],cwd=ROOT/"lean",capture_output=True,text=True)
    return run,path.read_text()

def main():
    identity=fixture()
    balanced_identity=json.loads(json.dumps(fixture()))
    for key in ["cleared_integer_polynomials"]:
        for i,p in enumerate(balanced_identity[key]):
            p[0][0]=[11]
            p.extend(polynomial(1 if i==0 else -1))
    for i,term in enumerate(balanced_identity["terms"]):
        term["numerator"][0][0]=[11]
        term["numerator"].extend(polynomial(1 if i==0 else -1))
    for i,term in enumerate(balanced_identity["original_rational_terms"]):
        term["numerator"][0][0]=[11]
        term["numerator"].extend(polynomial(1 if i==0 else -1,0,2 if i==0 else 8))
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
        balanced_ok,balanced_text=compile_case(balanced_identity,temporary/"balanced-valid",
            "JonesRec.Recon.SourceScalingRegression.BalancedValid",True)
        if balanced_ok.returncode:
            raise RuntimeError(balanced_ok.stdout+balanced_ok.stderr)
        balanced_audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",balanced_ok.stdout)
        if len(balanced_audits)!=4 or any(set(re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",axioms))-
            {"propext","Classical.choice","Quot.sound"} for name,axioms in balanced_audits):
            raise RuntimeError("Unexpected or missing balanced-case axiom audit")
        if "^(11 : ℕ)" not in balanced_text:
            raise RuntimeError("Balanced rendering lost explicit Nat exponent")
        balanced_bad=copy.deepcopy(balanced_identity)
        balanced_bad["original_rational_terms"][0]["numerator"][1][1]="2"
        balanced_rejected,balanced_bad_text=compile_case(balanced_bad,temporary/"balanced-corrupt",
            "JonesRec.Recon.SourceScalingRegression.BalancedCorrupt",True)
        if balanced_rejected.returncode==0 or "numerator_scaling" not in balanced_rejected.stdout:
            raise RuntimeError("Corrupted balanced source encoding was not rejected")
        if balanced_text.split(marker)[0].replace(".BalancedValid.",".Case.")!=\
           balanced_bad_text.split(marker)[0].replace(".BalancedCorrupt.",".Case."):
            raise RuntimeError("Balanced negative regression changed normalized algebra")
        integral=json.loads(json.dumps(identity))
        integral["term_integer_scales"]=["1","1"]
        integral["original_rational_terms"]=copy.deepcopy(integral["terms"])
        circuit_ok,circuit_text=compile_case(integral,temporary/"circuit-valid",
            "JonesRec.Recon.SourceScalingRegression.CircuitValid",original_circuits=True)
        if circuit_ok.returncode:
            raise RuntimeError(circuit_ok.stdout+circuit_ok.stderr)
        circuit_audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",circuit_ok.stdout)
        if len(circuit_audits)!=4 or any(set(re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",axioms))-
            {"propext","Classical.choice","Quot.sound"} for name,axioms in circuit_audits):
            raise RuntimeError("Unexpected or missing original-circuit axiom audit")
        circuit_bad=copy.deepcopy(integral)
        circuit_bad["original_rational_terms"][0]["numerator"][0][1]="2"
        circuit_rejected,circuit_bad_text=compile_case(circuit_bad,temporary/"circuit-corrupt",
            "JonesRec.Recon.SourceScalingRegression.CircuitCorrupt",original_circuits=True)
        if circuit_rejected.returncode==0 or "numerator_scaling" not in circuit_rejected.stdout:
            raise RuntimeError("Original-only circuit corruption was not rejected")
        if circuit_text.split(marker)[0].replace(".CircuitValid.",".Case.")!=\
           circuit_bad_text.split(marker)[0].replace(".CircuitCorrupt.",".Case."):
            raise RuntimeError("Original-circuit negative regression changed normalized algebra")
        chunked_ok,chunked_text=compile_case(integral,temporary/"chunked-valid",
            "JonesRec.Recon.SourceScalingRegression.ChunkedValid",original_circuits=True,
            circuit_chunk_nodes=2)
        if chunked_ok.returncode:
            raise RuntimeError(chunked_ok.stdout+chunked_ok.stderr)
        chunked_audits=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",chunked_ok.stdout)
        if len(chunked_audits)!=4 or any(set(re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",axioms))-
            {"propext","Classical.choice","Quot.sound"} for name,axioms in chunked_audits):
            raise RuntimeError("Unexpected or missing chunked-circuit axiom audit")
        if "_chunk" not in chunked_text:
            raise RuntimeError("Chunked regression did not exercise named subcircuits")
        chunked_rejected,_=compile_case(circuit_bad,temporary/"chunked-corrupt",
            "JonesRec.Recon.SourceScalingRegression.ChunkedCorrupt",original_circuits=True,
            circuit_chunk_nodes=2)
        if chunked_rejected.returncode==0 or "numerator_scaling" not in chunked_rejected.stdout:
            raise RuntimeError("Chunked original-only corruption was not rejected")
        try:
            EXPORTER.export(identity,["Q"],"synthetic-source",temporary/"nonintegral-circuit",
                            "packed",original_circuits=True)
        except ValueError:
            pass
        else:
            raise RuntimeError("Unsupported nonintegral original-circuit rendering accepted")
        absent=json.loads(json.dumps(integral))
        for key in ["denominator","cleared_integer_polynomials"]:
            polys=[absent[key]] if key=="denominator" else absent[key]
            for poly in polys:
                for e,n,d in poly:e.append(0)
        for terms in [absent["terms"],absent["original_rational_terms"]]:
            for term in terms:
                for key in ["numerator","denominator"]:
                    for e,n,d in term[key]:e.append(0)
        absent["original_rational_terms"][0]["numerator"][0][0][1]=1
        absent_rejected,absent_text=compile_case(absent,temporary/"absent-variable-corrupt",
            "JonesRec.Recon.SourceScalingRegression.AbsentVariableCorrupt",original_circuits=True,
            variables=["Q","N"])
        if absent_rejected.returncode==0 or "numerator_scaling" not in absent_rejected.stdout:
            raise RuntimeError("Original-only absent variable corruption was not rejected")
        if "Formal variable order: Q, N." not in absent_text:
            raise RuntimeError("Retained original-only variable was silently dropped")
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
        balanced_scaling_kernel_checked=True,balanced_original_only_corruption_rejected=True,
        original_circuits_kernel_checked=True,original_circuit_corruption_rejected=True,
        original_only_absent_variable_corruption_rejected=True,nonintegral_original_circuits_rejected=True,
        chunked_circuits_kernel_checked=True,chunked_original_only_corruption_rejected=True,
        valid_imported_axiom_audits=16,source_ann_all_proved=False)))

if __name__=="__main__":main()
