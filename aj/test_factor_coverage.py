"""Adversarial coverage bookkeeping tests; mock backend is not a math checker."""
import copy
from dataclasses import replace
import unittest
from factor_coverage import (Context, FactorClass, VerifiedOrderCover,
                             VerifiedClassExclusion, CoverageError, verify_manifest)

CTX = Context("a" * 64, "symbolic-sequence-v1", "Q(q)(Q)", "F(n), n>=0", 3, "user:PF=0")


class MockBackend:
    def __init__(self):
        self.universes = {0: (FactorClass("order0"),), 1: (FactorClass("family", 2),), 2: ()}
        self.scope = "all_right_factors"
        self.exclusion_scope = "entire_class"
        self.conclusion = "no_annihilator"
        self.premise_checked = False
        self.foreign = False

    def verify_premise_and_factor_principle(self, context):
        self.premise_checked = True

    def verify_order_cover(self, context, order, certificate):
        if certificate != "mock proof":
            raise CoverageError("no completeness proof")
        return VerifiedOrderCover(context, order, self.universes[order], self.scope)

    def verify_class_exclusion(self, context, order, factor_class, certificate):
        if certificate != "mock whole-class proof":
            raise CoverageError("family samples are not a proof")
        if self.foreign:
            context = replace(context, sequence_id="other")
        return VerifiedClassExclusion(context, order, factor_class.key, self.conclusion, self.exclusion_scope)


def manifest():
    return {"format": "factor-coverage/1", "context": vars(CTX).copy(), "orders": [
        {"order": k, "cover": "mock proof", "classes": [
            {"class": c.key, "certificate": "mock whole-class proof"}
            for c in MockBackend().universes[k]]} for k in range(CTX.order)]}


class CoverageTests(unittest.TestCase):
    def test_all_orders_and_whole_parameter_family(self):
        backend = MockBackend()
        report = verify_manifest(manifest(), CTX, backend)
        self.assertTrue(backend.premise_checked)
        self.assertEqual(report.covered_orders, (0, 1, 2))
        self.assertEqual(report.excluded_classes, 2)

    def test_missing_order_zero(self):
        m = manifest(); m["orders"].pop(0)
        with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())

    def test_missing_class_even_if_search_says_empty(self):
        m = manifest(); m["orders"][1]["classes"] = []
        with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())

    def test_finite_box_is_not_global(self):
        b = MockBackend(); b.scope = "degree_at_most_20"
        with self.assertRaises(CoverageError): verify_manifest(manifest(), CTX, b)

    def test_family_basis_and_parameter_samples_rejected(self):
        for scope in ("basis_representatives", "sampled_parameters"):
            b = MockBackend(); b.exclusion_scope = scope
            with self.assertRaises(CoverageError): verify_manifest(manifest(), CTX, b)

    def test_unresolved_family_not_minimal(self):
        b = MockBackend(); b.conclusion = "unresolved"
        with self.assertRaises(CoverageError): verify_manifest(manifest(), CTX, b)

    def test_manifest_complete_flag_rejected(self):
        m = manifest(); m["complete"] = True
        with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())

    def test_duplicate_order_or_class(self):
        for key in ("order", "class"):
            m = manifest()
            rows = m["orders"] if key == "order" else m["orders"][0]["classes"]
            rows.append(copy.deepcopy(rows[0]))
            with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())

    def test_wrong_sequence_or_operator(self):
        m = manifest(); m["context"]["operator_sha256"] = "b" * 64
        with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())
        b = MockBackend(); b.foreign = True
        with self.assertRaises(CoverageError): verify_manifest(manifest(), CTX, b)

    def test_germ_scope_cannot_masquerade_as_pointwise(self):
        with self.assertRaises(CoverageError): replace(CTX, semantics="eventual_germ")

    def test_bool_order_not_integer_order(self):
        m = manifest(); m["orders"][0]["order"] = False
        with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())

    def test_rejected_evidence_propagates(self):
        m = manifest(); m["orders"][1]["cover"] = {"complete": True}
        with self.assertRaises(CoverageError): verify_manifest(m, CTX, MockBackend())


if __name__ == "__main__":
    unittest.main()
