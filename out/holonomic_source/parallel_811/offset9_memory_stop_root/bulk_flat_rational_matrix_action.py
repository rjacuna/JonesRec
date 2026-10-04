"""Opt-in bulk lowering, preserving the original nested coefficient field."""
from flat_polynomial_lowering import lower_coefficients
from flat_rational_matrix_action import FlatRowAction


class BulkFlatRowAction(FlatRowAction):
    def from_flat(self, value):
        value = self.normalize_flat(value)
        def lower(polynomial):
            coefficients = lower_coefficients(polynomial, self.P)
            return self.U([self.F(coefficients.get(i, 0))
                for i in range(max(coefficients, default=-1) + 1)])
        return self.K(lower(value.numerator())) / self.K(lower(value.denominator()))
