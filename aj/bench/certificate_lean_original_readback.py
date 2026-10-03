#!/usr/bin/env python3
"""Independently decode literal Lean circuits against retained source fractions.

This is an export audit, not a theorem checker. It neither imports the renderer
nor evaluates Lean or Python source. Kernel checking and source-factor domains
remain separate obligations.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]


def module_path(value):
    path = Path(value)
    return path if path.is_absolute() else ROOT / path


def add(a, b):
    out = a.copy()
    for exponent, coefficient in b.items():
        out[exponent] = out.get(exponent, Fraction(0)) + coefficient
        if not out[exponent]:
            del out[exponent]
    return out


def mul(a, b):
    out = {}
    for exponent, coefficient in a.items():
        for other, factor in b.items():
            key = tuple(x + y for x, y in zip(exponent, other))
            out[key] = out.get(key, Fraction(0)) + coefficient * factor
    return {key: value for key, value in out.items() if value}


def decode(expression, dimension, definitions=None, _stack=(), _cache=None):
    definitions = definitions or {}
    cache = {} if _cache is None else _cache
    tokens = re.findall(r"\(|\)|\.\w+|-?\d+|[A-Za-z_][A-Za-z0-9_]*", expression)
    if "".join(tokens) != re.sub(r"\s+", "", expression):
        raise ValueError("Unsupported literal circuit syntax")
    position = 0
    zero = (0,) * dimension

    def token(expected=None):
        nonlocal position
        if position >= len(tokens):
            raise ValueError("Truncated circuit")
        value = tokens[position]
        position += 1
        if expected is not None and value != expected:
            raise ValueError(f"Expected {expected}, found {value}")
        return value

    def number():
        if position < len(tokens) and tokens[position] == "(":
            token("(")
            value = int(token())
            token(")")
            return value
        return int(token())

    def parse():
        if position < len(tokens) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", tokens[position]):
            name = token()
            if name not in definitions:
                raise ValueError(f"Unknown literal circuit reference {name}")
            if name in _stack:
                raise ValueError("Cyclic circuit reference")
            if name not in cache:
                cache[name] = decode(definitions[name], dimension, definitions,
                                     (*_stack, name), cache)
            return cache[name]
        token("(")
        operator = token()
        if operator == ".int":
            value = number()
            out = {zero: Fraction(value)} if value else {}
        elif operator == ".var":
            index = number()
            if not 0 <= index < dimension:
                raise ValueError("Variable outside retained dimension")
            out = {tuple(int(i == index) for i in range(dimension)): Fraction(1)}
        elif operator in (".add", ".mul"):
            left, right = parse(), parse()
            out = add(left, right) if operator == ".add" else mul(left, right)
        elif operator == ".pow":
            base, exponent = parse(), number()
            if exponent < 0:
                raise ValueError("Negative polynomial exponent")
            out = {zero: Fraction(1)}
            while exponent:
                if exponent & 1:
                    out = mul(out, base)
                exponent //= 2
                if exponent:
                    base = mul(base, base)
        else:
            raise ValueError(f"Unsupported circuit operator {operator}")
        token(")")
        return out

    result = parse()
    if position != len(tokens):
        raise ValueError("Trailing circuit tokens")
    return result


def audit_at_one(source, manifest):
    """Read the original four-variable literals, before any substitution.

    The specialization is part of the source presentation and is kernel bound
    separately. This audit still compares all original exponents, fractions,
    common/cleared polynomials, and preproduct domain guards.
    """
    raw = Path(source).read_bytes()
    artifact = json.loads(raw)
    source_hash = hashlib.sha256(raw).hexdigest()
    compact = artifact["schema"] == "JonesRec.born23.scalar.original.snapshot.v1"
    if compact:
        original_source_hash = artifact["original_source_sha256"]
    elif artifact["schema"] == "JonesRec.scalar_quotient.polynomial.v1":
        original_source_hash = source_hash
    else:
        raise ValueError("Unsupported original source schema")
    seen, count, hashes = set(), 0, []
    for item in json.loads(Path(manifest).read_text()):
        index = int(item["source_index"])
        if index in seen:
            raise ValueError("Duplicate source identity")
        seen.add(index)
        identity = artifact["identities"][str(index)] if compact else artifact["identities"][index]
        if index not in (61, 63, 85, 87, 97, 99) or identity["component"] not in (1, 3):
            raise ValueError("Unexpected actual joint-born identity")
        if item["source_sha256"] != original_source_hash:
            raise ValueError("Immutable source digest differs")
        if compact and item["snapshot_sha256"] != source_hash:
            raise ValueError("Immutable source subset digest differs")
        path = module_path(item["path"])
        text = path.read_text()
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if item["module_sha256"] != digest:
            raise ValueError("Module digest differs")
        declarations = re.findall(r"^def (\w+) : Expr (\d+) := (.*)$", text, re.M)
        definitions = {}
        for name, dimension, expression in declarations:
            if int(dimension) == 4:
                if name in definitions:
                    raise ValueError("Duplicate circuit declaration")
                definitions[name] = expression
        cache = {}

        def array(name, expected):
            nonlocal count
            declaration = re.search(r"^def " + name + r" : Fin (\d+) → Expr 4 := !\[(.*)\]$", text, re.M)
            if declaration is None or int(declaration[1]) != len(expected):
                raise ValueError(f"Incorrect original array {name}")
            references = [x.strip() for x in declaration[2].split(",")]
            if len(references) != len(expected):
                raise ValueError(f"Incorrect original array length {name}")
            for reference, original in zip(references, expected):
                if decode(reference, 4, definitions, _cache=cache) != source_polynomial(original, [0, 1, 2, 3]):
                    raise ValueError(f"Original source polynomial differs: {index}/{name}")
                count += 1

        original = identity["original_rational_terms"]
        array("originalNumeratorCircuits", [t["numerator"] for t in original])
        array("originalDenominatorCircuits", [t["denominator"] for t in original])
        array("originalClearedCircuits", identity["cleared_integer_polynomials"])
        array("originalSourceFactorGuards", identity["source_factor_denominator_original_guards"])
        common = re.search(r"^def originalCommon : Expr 4 := (.*)$", text, re.M)
        if common is None or decode(common[1], 4, definitions, _cache=cache) != source_polynomial(identity["denominator"], [0, 1, 2, 3]):
            raise ValueError("Original common denominator differs")
        count += 1
        if "def sigma : Fin 4 → Expr 3 := ![.var 0, .var 1, .var 2, .int 1]" not in text:
            raise ValueError("The source-required substitution changed")
        if identity["terms"] != original or int(identity["integer_clearing_scale"]) != 1 or any(
                int(scale) != 1 for scale in identity["term_integer_scales"]):
            raise ValueError("Original unscaled fractions changed")
        hashes.append({"path": str(path), "sha256": digest})
    return {"schema": 1, "immutable_source_sha256": original_source_hash,
            "audited_snapshot_sha256": source_hash,
            "source_indices": sorted(seen), "original_polynomials_independently_decoded": count,
            "every_original_coefficient_exponent_and_fraction_matches": True,
            "original_source_factor_guards_retained": True,
            "source_required_substitution": "X2=1", "module_sha256s": hashes,
            "kernel_bindings_complete": False, "ann_all_proved": False}


def source_polynomial(encoded, order):
    out = {}
    for exponent, numerator, denominator in encoded:
        if any(value for i, value in enumerate(exponent) if i not in order):
            raise ValueError("Original source variable was dropped")
        key = tuple(int(exponent[i]) for i in order)
        if any(value < 0 for value in key):
            raise ValueError("Original polynomial has negative exponent")
        out[key] = out.get(key, Fraction(0)) + Fraction(int(numerator), int(denominator))
    return {key: value for key, value in out.items() if value}


def audit(source, manifest, namespace, comparison_directory=None):
    raw = Path(source).read_bytes()
    artifact = json.loads(raw)
    if artifact["schema"] != "JonesRec.scalar_quotient.polynomial.v1":
        raise ValueError("Unsupported source schema")
    source_hash = hashlib.sha256(raw).hexdigest()
    identities = {str(item["direction"]).upper() + "_C" + str(item["component"]): item
                  for item in artifact["identities"]}
    marker = "/-! The normalized integer fractions"
    count, seen, hashes = 0, set(), []
    for module in json.loads(Path(manifest).read_text()):
        path = Path(module["path"])
        text = path.read_text()
        if module["source_sha256"] != source_hash:
            raise ValueError("Manifest source digest differs")
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if digest != module["module_sha256"]:
            raise ValueError("Manifest module digest differs")
        old = (Path(comparison_directory) / path.name).read_text() if comparison_directory else None
        for label in module["identities"]:
            if label in seen:
                raise ValueError("Duplicate identity")
            seen.add(label)
            name = namespace + "." + label
            before, block = text.split("namespace " + name + "\n", 1)
            block = block.split("end " + name + "\n", 1)[0]
            if old is not None:
                previous = old.split("namespace " + name + "\n", 1)[1].split("end " + name + "\n", 1)[0]
                if block.split(marker)[0] != previous.split(marker)[0]:
                    raise ValueError("Normalized certificate changed")
            variable_names = re.search(r"Formal variable order: (.*?)\.", before.rsplit("/-!", 1)[1])[1]
            order = [artifact["variables"].index(name) for name in variable_names.split(", ") if name]
            definitions = {name: expression for name, dimension, expression in
                           re.findall(r"^def (\w+) : Expr (\d+) := (.*)$", block, re.M)
                           if int(dimension) == len(order)}
            cache = {}
            for key, prefix in (("numerator", "originalNumeratorCircuit"),
                                ("denominator", "originalDenominatorCircuit")):
                for i, term in enumerate(identities[label]["original_rational_terms"]):
                    declaration = re.search(r"^def " + prefix + str(i) + r" : Expr (\d+) := (.*)$", block, re.M)
                    if declaration is None or int(declaration[1]) != len(order):
                        raise ValueError("Missing literal declaration or incorrect dimension")
                    if decode(declaration[2], len(order), definitions, _cache=cache) != source_polynomial(term[key], order):
                        raise ValueError(f"Original fraction differs: {label}/{key}/{i}")
                    count += 1
        hashes.append({"path": str(path), "sha256": digest})
    if seen != set(identities):
        raise ValueError("Manifest does not cover exactly the source identities")
    return {"schema": 1, "immutable_source_sha256": source_hash,
            "identities": len(seen), "original_rational_polynomials_independently_decoded": count,
            "normalized_certificate_sections_byte_identical": comparison_directory is not None,
            "every_original_coefficient_exponent_and_fraction_matches": True,
            "original_variable_exponents_not_dropped": True, "module_sha256s": hashes,
            "kernel_bindings_complete": False, "ann_all_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--namespace")
    parser.add_argument("--specialized-at-one", action="store_true")
    parser.add_argument("--comparison-directory", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    if args.specialized_at_one:
        result = audit_at_one(args.source, args.manifest)
    else:
        if args.namespace is None:
            parser.error("--namespace is required for the ordinary circuit audit")
        result = audit(args.source, args.manifest, args.namespace, args.comparison_directory)
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: value for key, value in result.items() if key != "module_sha256s"}))


if __name__ == "__main__":
    main()
