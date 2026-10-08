"""Certify longitude images for the existing Schubert-to-trefoil maps.

The entire word comparison is checked by the proved TrefoilRewrite rules.
No inference from a determinant or a Riley factorization is used.
"""
from pathlib import Path
from trefoil_quotients import ROOT, RULES, reduction
from riley import schubert_word


def peripheral_word(p, q):
    w = schubert_word(p, q)
    exponent = -2 * sum(e for _, e in w)
    return list(reversed(w)) + w + [(True, 1 if exponent >= 0 else -1)] * abs(exponent)


def comparison(p, q, degree):
    target = peripheral_word(3, 1) * degree
    word = peripheral_word(p, q) + [(a, -e) for a, e in reversed(target)]
    encode = {(True, 1): "Ba", (False, 1): "Abb", (True, -1): "Ab", (False, -1): "BBa"}
    return "".join(encode[a] for a in word)


def emit(p, q, label, degree=3):
    word = comparison(p, q, degree)
    steps, residual = reduction(word)
    if residual:
        raise ValueError(f"longitude comparison failed for {p}/{q}: {residual}")
    names = dict(a="a", b="b", c="c", A="ai", B="bi", C="ci")
    lines = ["import JonesRec.Character.PeripheralWords", f"import JonesRec.Character.Quotients.{label}", "",
             "/-! Generated longitude comparison; every rewriting step is kernel checked. -/",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "",
             f"namespace JonesRec.Character.Presentations.{label}", "namespace Peripheral"]
    chunks = [steps[i:i+40] for i in range(0, len(steps), 40)]
    for i, chunk in enumerate(chunks):
        lines.append(f"def chunk{i} : List TrefoilRewrite.Step := ["+
                     ", ".join(f"({r}, {pos})" for r, pos in chunk)+"]")
        before = f"encodeWord (peripheralComparison {p} {q} {degree})" if i == 0 else f"state{i}"
        for r, pos in chunk:
            lhs, rhs = RULES[r]
            assert word[pos:pos+len(lhs)] == lhs
            word = word[:pos]+rhs+word[pos+len(lhs):]
        after = "[]"
        if word:
            after = f"state{i+1}"
            lines.append(f"def {after} : List TrefoilRewrite.Letter := ["+
                         ", ".join("."+names[c] for c in word)+"]")
        lines += [f"theorem checked{i} : TrefoilRewrite.run chunk{i} ({before}) = some ({after}) := by decide +kernel"]
    lines += ["theorem value_eq_one : TrefoilRewrite.value alpha beta",
              f"    (encodeWord (peripheralComparison {p} {q} {degree})) = 1 := by"]
    for i in range(len(chunks)):
        lines.append(f"  have h{i} := TrefoilRewrite.run_sound alpha beta trefoil_relation chunk{i} _ _ checked{i}")
    proof=f"h{len(chunks)-1}"
    for i in reversed(range(len(chunks)-1)):
        proof=f"h{i}.trans ({proof})"
    lines += [f"  exact {proof}", "end Peripheral", "",
              f"theorem longitude_image : quotient (peripheralElement {p} {q}) = trefoilLongitude^{degree} := by",
              "  rw [quotient, schubertHom_peripheral]",
              f"  exact peripheralComparison_sound {p} {q} {degree} Peripheral.value_eq_one",
              f"end JonesRec.Character.Presentations.{label}",
              f"#print axioms JonesRec.Character.Presentations.{label}.longitude_image", ""]
    return "\n".join(lines),len(steps)


if __name__ == "__main__":
    out=ROOT/"lean/JonesRec/Character/Peripheral"
    out.mkdir(parents=True,exist_ok=True)
    for p,q,label in [(9,1,"K91"),(27,5,"K96"),(45,19,"K923")]:
        source,n=emit(p,q,label)
        (out/(label+".lean")).write_text(source)
        print(f"{label}: {n} checked word rewrites, longitude power 3",flush=True)
