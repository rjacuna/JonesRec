"""Small deterministic runtime checks; never starts knot certification."""
import hashlib
import importlib.metadata
import json
import platform
from pathlib import Path
import sage.all
from sage.all import QQ, PolynomialRing, matrix
import sage.version
import ore_algebra
from ore_algebra import OreAlgebra
import snappy
import psutil

def main(expected_architecture="x86_64"):
    ring=PolynomialRing(QQ,names=('q','Q'))
    q,Q=ring.gens();field=ring.fraction_field()
    algebra=OreAlgebra(field,('E',{field(q):field(q),field(Q):field(q*Q)},{}))
    E=algebra.gen()
    assert E*field(Q)==field(q*Q)*E
    assert matrix(QQ,[[1,2],[3,5]]).det()==-1
    exterior=snappy.Link('4_1').exterior()
    assert exterior.num_cusps()==1
    assert platform.machine()==expected_architecture
    result={'schema':'jonesrec-runtime-check-v1','architecture':platform.machine(),
            'sage':sage.version.version,'python':platform.python_version(),
            'ore_algebra':importlib.metadata.version('ore_algebra'),
            'snappy':snappy.__version__,'psutil':psutil.__version__,
            'EQ_equals_qQE':True,
            'exact_linear_algebra':True,'snappy_smoke':True,
            'optional_analytic_extensions':False,'annihilation_started':False}
    print(json.dumps(result,sort_keys=True))

if __name__=='__main__':
    main()
