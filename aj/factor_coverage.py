"""Fail-closed coverage bookkeeping for generic right-factor minimality proofs.

This module is NOT a factor-search completeness theorem or a certificate
arithmetic checker. A trusted backend must regenerate/prove a global cover of
ALL right factors at each smaller order, and check every class exclusion.
Finite search boxes, samples of parameter families, and a solver's ``complete``
flag are not accepted as covers. There is deliberately no JSON-only CLI that
could mistake such flags for mathematical evidence.

The premise is a nonzero order-r P annihilating F at every index. Its proof or
explicit user assumption is identified by ``annihilation_premise`` and must be
validated by the backend. Over the Ore coefficient field, a smaller minimal
annihilator right-divides P; the backend also validates that factor-reduction
principle for the specified sequence semantics. Order zero is included.

An adapter for mincert/1 must account for its specialized/germ semantics and
cofactor reduction, rather than copying its class list into this manifest.
Packed versus native checking is a backend choice; it cannot replace coverage.
"""
from dataclasses import dataclass
from typing import Any, Mapping, Protocol, Tuple


class CoverageError(ValueError):
    """The manifest is malformed, incomplete, or its evidence was rejected."""


@dataclass(frozen=True)
class Context:
    operator_sha256: str
    sequence_id: str
    coefficient_field: str
    indexing: str
    order: int
    annihilation_premise: str
    semantics: str = "pointwise_all_indices"

    def __post_init__(self):
        if (not isinstance(self.operator_sha256, str) or len(self.operator_sha256) != 64
                or any(c not in "0123456789abcdef" for c in self.operator_sha256)):
            raise CoverageError("operator_sha256 must be a canonical SHA-256 digest")
        if type(self.order) is not int or self.order < 0:
            raise CoverageError("operator order must be a nonnegative integer")
        for name in ("sequence_id", "coefficient_field", "indexing", "annihilation_premise"):
            if not isinstance(getattr(self, name), str) or not getattr(self, name):
                raise CoverageError("context %s must be a nonempty string" % name)
        if self.semantics != "pointwise_all_indices":
            raise CoverageError("this verifier requires pointwise all-index semantics")


@dataclass(frozen=True)
class FactorClass:
    key: str
    # None permits an algebraic parameter variety of unknown dimension.
    # Its exclusion must still cover the entire class.
    parameter_dimension: int | None = None

    def __post_init__(self):
        if not isinstance(self.key, str) or not self.key:
            raise CoverageError("class key must be a nonempty string")
        d = self.parameter_dimension
        if d is not None and (type(d) is not int or d < 0):
            raise CoverageError("parameter dimension must be nonnegative or unknown")


@dataclass(frozen=True)
class VerifiedOrderCover:
    context: Context
    order: int
    classes: Tuple[FactorClass, ...]
    scope: str = "all_right_factors"


@dataclass(frozen=True)
class VerifiedClassExclusion:
    context: Context
    order: int
    class_key: str
    # Either no factor exists, or every represented factor fails to annihilate F.
    conclusion: str
    scope: str = "entire_class"


class Backend(Protocol):
    def verify_premise_and_factor_principle(self, context: Context) -> None:
        """Check/record PF=0 and the right-factor reduction theorem in this context.

        Raise on failure. A user assumption is allowed only when this backend's
        assumption policy explicitly accepts the identified premise.
        """

    def verify_order_cover(self, context: Context, order: int,
                           certificate: Any) -> VerifiedOrderCover:
        """Independently prove/regenerate a cover, not trust a supplied class list.

        An empty cover requires a proof that no right factor of that order
        exists. Return global scope only if all coefficient degrees and all
        parameter families are covered.
        """

    def verify_class_exclusion(self, context: Context, order: int,
                               factor_class: FactorClass,
                               certificate: Any) -> VerifiedClassExclusion:
        """Verify the whole class, including every parameter value.

        A rank-(m-1) witness plus an exact nonzero class solution can establish
        uniqueness; exact division and a nonzero sequence value then exclude
        that unique factor. Larger kernels need family-wide evidence: checking
        basis representatives or a finite set of parameter values is inadequate.
        """


@dataclass(frozen=True)
class CoverageReport:
    context: Context
    covered_orders: Tuple[int, ...]
    excluded_classes: int
    result: str = "minimal_relative_to_checked_premise"


def _record(obj: Any, keys: set[str], where: str) -> Mapping[str, Any]:
    if not isinstance(obj, Mapping) or set(obj) != keys:
        raise CoverageError("%s requires exactly fields %s" % (where, sorted(keys)))
    return obj


def _index(records: Any, field: str, where: str) -> dict:
    if not isinstance(records, list):
        raise CoverageError("%s must be a list" % where)
    out = {}
    for row in records:
        if not isinstance(row, Mapping) or field not in row:
            raise CoverageError("%s entry lacks %s" % (where, field))
        key = row[field]
        if field == "order" and (type(key) is not int or key < 0):
            raise CoverageError("order must be a nonnegative integer")
        if field == "class" and (not isinstance(key, str) or not key):
            raise CoverageError("class must be a nonempty string")
        if key in out:
            raise CoverageError("duplicate %s %r" % (field, key))
        out[key] = row
    return out


def verify_manifest(manifest: Mapping[str, Any], expected: Context,
                    backend: Backend) -> CoverageReport:
    """Check coverage using separately supplied source identity and proof backend.

    Format factor-coverage/1: context is Context's exact field dictionary;
    orders contains {order, cover, classes:[{class, certificate}]}. ``cover``
    and ``certificate`` are opaque backend evidence, never trusted declarations.
    Failure returns no minimality report. Backend exceptions propagate.
    """
    obj = _record(manifest, {"format", "context", "orders"}, "manifest")
    if obj["format"] != "factor-coverage/1":
        raise CoverageError("unsupported coverage format")
    if not isinstance(expected, Context) or obj["context"] != vars(expected):
        raise CoverageError("manifest is not bound to the expected operator/sequence context")
    orders = _index(obj["orders"], "order", "orders")
    if set(orders) != set(range(expected.order)):
        raise CoverageError("must cover exactly all smaller orders, including zero")
    backend.verify_premise_and_factor_principle(expected)
    count = 0
    for order in range(expected.order):
        row = _record(orders[order], {"order", "cover", "classes"}, "order entry")
        cover = backend.verify_order_cover(expected, order, row["cover"])
        if (not isinstance(cover, VerifiedOrderCover) or cover.context != expected
                or type(cover.order) is not int or cover.order != order
                or cover.scope != "all_right_factors"):
            raise CoverageError("backend did not certify a global cover in this context")
        if not isinstance(cover.classes, tuple) or any(not isinstance(c, FactorClass) for c in cover.classes):
            raise CoverageError("backend returned an invalid class universe")
        keys = [c.key for c in cover.classes]
        if len(set(keys)) != len(keys):
            raise CoverageError("backend class universe has duplicate keys")
        decisions = _index(row["classes"], "class", "class decisions")
        if set(decisions) != set(keys):
            raise CoverageError("class decisions do not equal the regenerated class universe")
        for factor_class in cover.classes:
            decision = _record(decisions[factor_class.key], {"class", "certificate"}, "class decision")
            checked = backend.verify_class_exclusion(expected, order, factor_class, decision["certificate"])
            if (not isinstance(checked, VerifiedClassExclusion) or checked.context != expected
                    or type(checked.order) is not int or checked.order != order
                    or checked.class_key != factor_class.key or checked.scope != "entire_class"
                    or checked.conclusion not in {"empty", "no_annihilator"}):
                raise CoverageError("class lacks a verified whole-class exclusion")
            count += 1
    return CoverageReport(expected, tuple(range(expected.order)), count)
