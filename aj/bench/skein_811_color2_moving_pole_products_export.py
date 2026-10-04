"""Bind the checked first-axis balances to their exact flux/basis products.

Only the missing products of the existing immutable packet are emitted. The
original nineteen-term balances are reused, not recalculated. Kernel acceptance
must use memory_guard; this exporter itself makes no accepted-proof claim.
"""
import hashlib
import json
import re
from pathlib import Path

from skein_811_color2_saved_incident_export import PACKET_SHA, key, polynomial

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
NAME = "K811Color2FirstAxisMovingPoleProducts811"
GUARD_SHA = "8be5f424b369e12b3af67717967f9403a48f7d3bbcfde69db35b0785691d40ba"


def pinned(path, expected):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError("changed immutable product input: " + str(path))
    return json.loads(raw)


def circuit_data(component):
    name = "FULLINCIDENT_N_1_C" + str(component) + ("Split" if component == 3 else "")
    path = ROOT / "lean/JonesRec/Skein/K811Color2FirstAxisPacked" / (
        name + "/Data.lean" if component == 3 else name + ".lean")
    text = path.read_text()
    definitions = dict(re.findall(r"^def (p\d+(?:_chunk\d+)?) : Expr 4 := (.+)$", text, re.M))
    arrays = []
    for role in ["Numerator", "Denominator"]:
        match = re.search(r"^def original" + role + r"Circuits .* := !\[(.+)\]$", text, re.M)
        refs = match.group(1).split(", ")
        if len(refs) != 19:
            raise ValueError("changed original circuit dimension")
        arrays.append(refs)
    return "K811Color2FirstAxisPacked." + name, definitions, arrays


def dependencies(definitions, refs):
    seen = set()
    def visit(ref):
        if ref in seen:
            return
        seen.add(ref)
        for child in re.findall(r"\bp\d+(?:_chunk\d+)?\b", definitions[ref]):
            visit(child)
    for ref in refs:
        visit(ref)
    return sorted(seen)


def recipe(guards, denominator):
    matches = [r for r in guards["original_guard_rows"]
               if key(r["original"]) == key(denominator)]
    if not matches:
        raise ValueError("missing retained denominator factor recipe")
    row = matches[0]
    if row["unit"][1] != "1" or int(row["unit"][0]) not in (-1, 1):
        raise ValueError("nonunit denominator recipe")
    return int(row["unit"][0]), row["factors"]


def nonzero_lines(expression, definition, factor_recipe, indent="  "):
    unit, factors = factor_recipe
    product = f"({unit} : K)"
    proof = f"(by norm_num : ({unit} : K) ≠ 0)"
    for index, exponent in factors:
        product += f" * (factorValue v N X Y {index})^{exponent}"
        proof = f"(mul_ne_zero {proof} (pow_ne_zero {exponent} (hF {index})))"
    return [f"{indent}have he : {expression} = {product} := by",
            f"{indent}  simp [{definition}" + (",factorValue" if factors else "") + "] <;> ring",
            f"{indent}rw [he]", f"{indent}exact {proof}"]


def main():
    packet = pinned(OUT / "skein_811_color2_first_axis_moving_pole_bundle.json", PACKET_SHA)
    guards = pinned(OUT / "skein_811_color2_first_axis_all_guard_factors.json", GUARD_SHA)
    if packet["variables"] != ["v", "N", "X", "Y"] or not packet["exact_original76term_replay"]:
        raise ValueError("changed original term packet")
    coefficients, shifts = packet["coefficient13"], packet["shifted_flux4"]
    if len(coefficients) != 13 or len(shifts) != 4:
        raise ValueError("changed source shape")
    if any(e[2] for f in coefficients for role in ["numerator", "denominator"]
           for e, _, _ in f[role]):
        raise ValueError("coefficient depends on first index")
    L = [
        "import JonesRec.Skein.K811Color2FirstAxisOriginalActual811",
        "import JonesRec.Skein.K811Color2FirstAxisOriginalVector811",
        "import JonesRec.Skein.K811Color2FirstAxisSourceAliases811",
        "import JonesRec.Skein.K811Color2FirstAxisSavedIncident811",
        "import JonesRec.Skein.K811Color2FirstAxisSavedBasis811",
        f"/-! Exact product meanings of the retained balance, bundle SHA256 {PACKET_SHA}.",
        "The checked nineteen-term laws are reused; no Ann or source-zero premise. -/",
        f"namespace JonesRec.Skein.{NAME}",
        "open Recon.PolynomialCircuit K811Color2FirstAxisFactorDomain811",
        "open K811Color2FirstAxisSavedIncident811 K811Color2FirstAxisSavedBasis811",
        "open K811Color2FirstAxisOriginalVector811",
        "open Holonomic.Boundary13State811 (tailBits)",
        "open scoped BigOperators", "noncomputable section",
        "variable {K : Type*} [Field K]",
        "set_option maxHeartbeats 2000000", "set_option maxRecDepth 100000",
    ]
    for i, fraction in enumerate(coefficients):
        for role in ["numerator", "denominator"]:
            L.append(f"def coefficient{role.title()}{i} (v N Y : K) : K := {polynomial(fraction[role])}")
    L += ["def savedCoefficient (v N Y : K) : Fin 13 → K := ![" + ", ".join(
        f"coefficientNumerator{i} v N Y / coefficientDenominator{i} v N Y" for i in range(13)) + "]"]
    for j, fraction in enumerate(shifts):
        for role in ["numerator", "denominator"]:
            L.append(f"def shifted{role.title()}{j} (v N X Y : K) : K := {polynomial(fraction[role])}")
    L += ["def shiftedFlux (v N X Y : K) : Fin 4 → K := ![" + ", ".join(
        f"shiftedNumerator{j} v N X Y / shiftedDenominator{j} v N X Y" for j in range(4)) + "]"]
    L += [
        "theorem coefficient_denominator_nonzero (v N X Y : K)",
        "    (hF : ∀ r, factorValue v N X Y r ≠ 0) (i : Fin 13) :",
        "    (![" + ", ".join(f"coefficientDenominator{i} v N Y" for i in range(13)) + "] i) ≠ 0 := by",
        "  fin_cases i",
    ]
    for i, fraction in enumerate(coefficients):
        L.append(f"  · change coefficientDenominator{i} v N Y ≠ 0")
        L += nonzero_lines(f"coefficientDenominator{i} v N Y", f"coefficientDenominator{i}",
                           recipe(guards, fraction["denominator"]), "    ")
    L += [
        "theorem shifted_denominator_nonzero (v N X Y : K)",
        "    (hF : ∀ r, factorValue v N X Y r ≠ 0) (j : Fin 4) :",
        "    (![" + ", ".join(f"shiftedDenominator{j} v N X Y" for j in range(4)) + "] j) ≠ 0 := by",
        "  fin_cases j",
    ]
    for j, fraction in enumerate(shifts):
        L.append(f"  · change shiftedDenominator{j} v N X Y ≠ 0")
        L += nonzero_lines(f"shiftedDenominator{j} v N X Y", f"shiftedDenominator{j}",
                           recipe(guards, fraction["denominator"]), "    ")
    L += [
        "private theorem neg_product_fraction (a b c d e f : K)",
        "    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)",
        "    (h : a*(d*f) = -(c*e)*b) : a/b = -(c/d)*(e/f) := by",
        "  calc",
        "    a/b = -(c*e)/(d*f) := (div_eq_div_iff hb (mul_ne_zero hd hf)).mpr h",
        "    _ = -(c/d)*(e/f) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring",
        "theorem shifted_flux_alias (v N X Y : K) (j : Fin 4) :",
        "    shiftedFlux v N X Y j = originalFlux v N (v^2*X) Y (tailBits j).1 (tailBits j).2 := by",
        "  fin_cases j",
        "  · change shiftedNumerator0 v N X Y / shiftedDenominator0 v N X Y =",
        "      K811Color2FirstAxisMovingPole811.flux v N (v^2*X) Y",
        "    unfold K811Color2FirstAxisMovingPole811.flux",
        "    apply congrArg₂ (fun a b : K => a/b)",
        "    · unfold shiftedNumerator0; ring", "    · unfold shiftedDenominator0; ring",
    ]
    for c in range(1, 4):
        ns, definitions, arrays = circuit_data(c)
        num, den = arrays[0][5], arrays[1][5]
        num_deps = ",".join(ns + "." + d for d in dependencies(definitions, [num]))
        den_deps = ",".join(ns + "." + d for d in dependencies(definitions, [den]))
        L += [
            f"  · change shiftedNumerator{c} v N X Y / shiftedDenominator{c} v N X Y =",
            f"      eval ![v,N,v^2*X,Y] {ns}.{num} / eval ![v,N,v^2*X,Y] {ns}.{den}",
            "    apply congrArg₂ (fun a b : K => a/b)",
            f"    · simp only [shiftedNumerator{c},{num_deps},eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring",
            f"    · simp only [shiftedDenominator{c},{den_deps},eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val] <;> ring",
        ]
    for i, target in [(0, "constant"), (1, "pole_coefficient")]:
        L += [
            f"theorem coefficient{i}_alias (v N Y : K) :",
            f"    savedCoefficient v N Y {i} = K811Color2FirstAxisMovingPole811.{target} v N Y := by",
            f"  change coefficientNumerator{i} v N Y / coefficientDenominator{i} v N Y = _",
            f"  unfold K811Color2FirstAxisMovingPole811.{target}",
            "  apply congrArg₂ (fun a b : K => a/b)",
            f"  · unfold coefficientNumerator{i}; ring",
            f"  · unfold coefficientDenominator{i}; ring",
        ]
    L += [
        "theorem incident00_literal (v N X Y : K) :",
        "    savedIncident v N X Y 0 0 = K811Color2FirstAxisLiteral811.literal1 v N X Y := by",
        "  change numerator00 v N X Y / denominator00 v N X Y = _",
        "  unfold K811Color2FirstAxisLiteral811.literal1",
        "  apply congrArg₂ (fun a b : K => a/b)",
        "  · unfold numerator00 K811Color2FirstAxisLiteral811.numerator1; ring",
        "  · unfold denominator00 K811Color2FirstAxisLiteral811.denominator1; ring",
        "def termMeaning (v N X Y : K) (c : Fin 4) : Fin 19 → K := ![" + ", ".join(
            ["K811Color2FirstAxisLiteral811.literal0 v N X Y"] +
            [f"-(shiftedFlux v N X Y {j}) * savedIncident v N X Y {j} c" for j in range(4)] +
            ["originalFlux v N X Y (tailBits c).1 (tailBits c).2"] +
            [f"-(savedCoefficient v N Y {i}) * savedBasis v N X Y {i} c" for i in range(13)]) + "]",
    ]
    for c in range(1, 4):
        ns, definitions, arrays = circuit_data(c)
        guard_ns = f"K811Color2FirstAxisC{c}DenominatorGuards811"
        L += [
            f"theorem original_terms{c}_alias (v N X Y : K)",
            "    (hF : ∀ r, factorValue v N X Y r ≠ 0) (r : Fin 19) :",
            f"    eval ![v,N,X,Y] ({ns}.originalNumeratorCircuits r) /",
            f"      eval ![v,N,X,Y] ({ns}.originalDenominatorCircuits r) = termMeaning v N X Y {c} r := by",
            "  fin_cases r",
            f"  · exact K811Color2FirstAxisSourceAliases811.original_source{c}_alias _ _ _ _",
        ]
        for r in range(1, 19):
            num, den = arrays[0][r], arrays[1][r]
            refs = ",".join(ns + "." + d for d in dependencies(definitions, [num, den]))
            lhs = f"eval ![v,N,X,Y] {ns}.{num} / eval ![v,N,X,Y] {ns}.{den}"
            if r == 5:
                L += ["  · rfl"]
                continue
            fraction = packet["original_terms4x19"][c][r]
            if not fraction["numerator"]:
                if 1 <= r <= 4:
                    j = r-1
                    zeros = f"shiftedFlux,savedIncident,numerator,denominator,numerator{j}{c},denominator{j}{c}"
                else:
                    i = r-6
                    zeros = "savedCoefficient,savedBasis," + ",".join(
                        f"K811Color2FirstAxisSavedBasis811.literal{k}" for k in range(6))
                    if not coefficients[i]["numerator"]:
                        zeros += f",coefficientNumerator{i}"
                L += [f"  · simp [termMeaning,{ns}.originalNumeratorCircuits,",
                      f"      {ns}.originalDenominatorCircuits,{refs},eval,{zeros}]"]
                continue
            L += [f"  · have ha := {guard_ns}.original_nonzero v N X Y hF ({r} : Fin 19)",
                  f"    change eval ![v,N,X,Y] {ns}.{den} ≠ 0 at ha"]
            if r <= 4:
                j = r-1
                L += [f"    have hb := shifted_denominator_nonzero v N X Y hF ({j} : Fin 4)",
                      f"    change shiftedDenominator{j} v N X Y ≠ 0 at hb",
                      f"    have hc := denominator_nonzero v N X Y hF ({j} : Fin 4) ({c} : Fin 4)",
                      f"    change denominator{j}{c} v N X Y ≠ 0 at hc",
                      f"    change {lhs} = -(shiftedNumerator{j} v N X Y / shiftedDenominator{j} v N X Y) *",
                      f"      (numerator{j}{c} v N X Y / denominator{j}{c} v N X Y)",
                      "    apply neg_product_fraction _ _ _ _ _ _ ha hb hc",
                      f"    simp only [{refs},eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,shiftedNumerator{j},shiftedDenominator{j},numerator{j}{c},denominator{j}{c}]",
                      "    all_goals ring"]
            else:
                i = r-6
                basis = packet["basis13x4"][i][c]
                bn, bd = polynomial(basis["numerator"]), polynomial(basis["denominator"])
                basis_recipe = recipe(guards, basis["denominator"])
                unit, factors = basis_recipe
                product = f"({unit} : K)" + "".join(
                    f" * (factorValue v N X Y {f})^{e}" for f, e in factors)
                proof = f"(by norm_num : ({unit} : K) ≠ 0)"
                for f, e in factors:
                    proof = f"(mul_ne_zero {proof} (pow_ne_zero {e} (hF {f})))"
                L += [f"    have hb := coefficient_denominator_nonzero v N X Y hF ({i} : Fin 13)",
                      f"    change coefficientDenominator{i} v N Y ≠ 0 at hb"]
                if not factors:
                    L += [f"    have hc : ({bd}) ≠ 0 := by norm_num"]
                else:
                    L += [f"    have hc : ({bd}) ≠ 0 := by",
                          f"      have he : ({bd}) = {product} := by simp [factorValue] <;> ring",
                          "      rw [he]", f"      exact {proof}"]
                L += [
                      f"    change {lhs} = -(coefficientNumerator{i} v N Y / coefficientDenominator{i} v N Y) *",
                      f"      (({bn}) / ({bd}))",
                      "    apply neg_product_fraction _ _ _ _ _ _ ha hb hc",
                      f"    simp only [{refs},eval,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,coefficientNumerator{i},coefficientDenominator{i}]",
                      "    all_goals ring"]
    L += ["#print axioms shifted_flux_alias"] + [f"#print axioms original_terms{c}_alias" for c in range(1, 4)]
    L += ["end", f"end JonesRec.Skein.{NAME}"]
    # Each term proof is compiled in a fresh Lean process. The shared definitions
    # and final joins retain precisely the same statement, but one large module
    # no longer retains all preceding circuit-expansion proof states.
    first = L.index("theorem original_terms1_alias (v N X Y : K)")
    start = L.index(f"namespace JonesRec.Skein.{NAME}")
    end_header = next(i for i, line in enumerate(L) if line.startswith("def coefficientNumerator0"))
    header = L[start:end_header]
    footer = ["end", f"end JonesRec.Skein.{NAME}"]
    modules = []

    def emit(suffix, lines, endpoints):
        module = f"JonesRec.Skein.{NAME}" + ("." + suffix if suffix else "")
        destination = ROOT / "lean" / (module.replace(".", "/") + ".lean")
        source = "\n".join(lines) + "\n"
        if destination.exists() and destination.read_text() != source:
            raise ValueError("preserve existing product source before changing attempt")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(source)
        modules.append(dict(module=module,source=str(destination.relative_to(ROOT / "lean")),
                            olean=".lake/build/lib/lean/" + module.replace(".", "/") + ".olean",
                            sha256=hashlib.sha256(source.encode()).hexdigest(),
                            bytes=len(source.encode()),endpoints=endpoints))

    core = [line.replace("private theorem neg_product_fraction", "theorem neg_product_fraction")
            for line in L[:first]]
    core_endpoints = [f"JonesRec.Skein.{NAME}." + t for t in
                      ["shifted_flux_alias", "coefficient0_alias", "coefficient1_alias", "incident00_literal"]]
    emit("Core", core + ["#print axioms " + e for e in core_endpoints] + footer,core_endpoints)
    joins = []
    leaves = []
    for c in range(1,4):
        begin = L.index(f"theorem original_terms{c}_alias (v N X Y : K)")
        stop = L.index(f"theorem original_terms{c+1}_alias (v N X Y : K)") if c < 3 else \
            next(i for i in range(begin,len(L)) if L[i].startswith("#print axioms"))
        statement = L[begin:begin+4]
        assert statement[-1].endswith(" := by")
        assert L[begin+4] == "  fin_cases r"
        branch_starts = [i for i in range(begin+5,stop) if L[i].startswith("  ·")]
        assert len(branch_starts)==19
        ns, _, arrays = circuit_data(c)
        for r, bs in enumerate(branch_starts):
            be = branch_starts[r+1] if r < 18 else stop
            body = ["  " + L[bs][4:]] + [line[2:] for line in L[bs+1:be]]
            theorem = f"original_term{c}_{r}_alias"
            endpoint=f"JonesRec.Skein.{NAME}.{theorem}"
            leaf_statement=[f"theorem {theorem} (v N X Y : K)",
                            "    (hF : ∀ r, factorValue v N X Y r ≠ 0) :",
                            f"    eval ![v,N,X,Y] ({ns}.originalNumeratorCircuits {r}) /",
                            f"      eval ![v,N,X,Y] ({ns}.originalDenominatorCircuits {r}) = termMeaning v N X Y {c} {r} := by"]
            suffix=f"TermC{c}R{r:02}"
            emit(suffix,[f"import JonesRec.Skein.{NAME}.Core",*header,*leaf_statement,*body,
                         "#print axioms " + endpoint,*footer],[endpoint])
            leaves.append(f"import JonesRec.Skein.{NAME}.{suffix}")
        joins += statement + ["  fin_cases r"] + \
            [f"  · exact original_term{c}_{r}_alias v N X Y hF" for r in range(19)]
    endpoints=[f"JonesRec.Skein.{NAME}.original_terms{c}_alias" for c in range(1,4)]
    emit("",leaves+header+joins+["#print axioms "+e for e in endpoints]+footer,endpoints)
    manifest=OUT / "skein_811_color2_moving_pole_product_modules.json"
    manifest.write_text(json.dumps(dict(schema="811.moving.pole.product.modules.v1",modules=modules,
                                       kernel_checked=False,whole_W2_proved=False,ann_all_proved=False),indent=2)+"\n")
    print(json.dumps(dict(manifest=str(manifest.relative_to(ROOT)),modules=len(modules),
                          original_balances_reused=True,kernel_checked=False,whole_W2_proved=False)))


if __name__ == "__main__":
    main()
