"""JonesRec's Sage notebook interface. Importing this package starts no jobs.

    from jonesrec import Knot, Operator, q, Q, E
    K = Knot('3_1')
    J = K.J()
    L = K.operator('A')
    L(J, 2)
    L.certify_annihilation()
    L(J).certify_minimality()

E shifts the sequence index; Q multiplies by q to that index. EQ = qQE.
"""
from .api import Knot, Operator, Sequence, OperatorApplication, Certificate
from ._backend import BackendError, MissingDataError
from .connectivity import ConnectivityDiagram, Diagram
from .peripheral_diagram import PeripheralDiagram
from .tangle import Tangle

__all__ = ['Knot', 'Operator', 'Sequence', 'OperatorApplication', 'Certificate',
           'BackendError', 'MissingDataError', 'Diagram', 'ConnectivityDiagram', 'PeripheralDiagram', 'Tangle', 'q', 'Q', 'E']


def __getattr__(name):
    if name in ('q', 'Q', 'E'):
        from ._algebra import rings
        _, q, Q, algebra = rings()
        return {'q': q, 'Q': Q, 'E': algebra.gen()}[name]
    raise AttributeError(name)
