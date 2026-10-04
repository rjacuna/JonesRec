"""Opt-in exact-identity dispatcher for original source and color matrices.

Unrelated matrices and all equality/conversion operations retain the inherited
source backend. Both matrices are immutable after their exact binding checks.
"""
from tensor174_rational_matrix_action import Tensor174RowAction
from color174_rational_matrix_action import Color174RowAction

class SourceColor174RowAction(Tensor174RowAction):
    def __init__(self,nested,source_matrix,color_matrix,trace=False):
        if source_matrix is color_matrix:
            raise ValueError('source and color identities must be distinct')
        super().__init__(nested,source_matrix,trace=trace)
        self.color_action=Color174RowAction(nested,color_matrix,trace=trace)

    def bind_color(self):
        return self.color_action.bind_source()

    def __call__(self,row,original):
        if original is self.color_action.source:
            return self.color_action(row,original)
        return super().__call__(row,original)
