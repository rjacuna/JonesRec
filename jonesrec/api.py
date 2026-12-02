"""Public, lazy notebook objects. Heavy work stays in the existing engines."""
import copy
import hashlib
import html
import json
from pathlib import Path
import re
import sqlite3

from . import _backend
from ._algebra import rings, read_coefficient, laurent, wire_laurent, matrix, operator_polynomial
from ._display import Coefficient, fits, instruction


def integer(value, label='index', minimum=0):
    from sage.all import ZZ
    if isinstance(value, (bool, float)):
        raise ValueError(f'{label} must be an integer >= {minimum}.')
    try:
        result = int(ZZ(value))
    except (TypeError, ValueError) as exc:
        raise ValueError(f'{label} must be an integer >= {minimum}.') from exc
    if (minimum is not None and result < minimum) or result != value:
        raise ValueError(f'{label} must be an integer >= {minimum}.')
    return result


def kind(value):
    name = str(value).upper()
    if name not in ('A', 'H', 'C'):
        raise ValueError("operator_class must be 'A' (Jones) or 'H' (Habiro).")
    return 'H' if name == 'C' else name


def _load_json(value):
    if isinstance(value, (str, Path)):
        return json.loads(Path(value).expanduser().read_text())
    return copy.deepcopy(value)


def _stored_laurent(text):
    """The database's flat integer Laurent format; no recursive expression parsing."""
    values={}
    for term in text.split(' + '):
        if '*q^' in term:
            coefficient,exponent=term.split('*q^')
        else:
            coefficient,exponent=term,'0'
        exponent=int(exponent); values[exponent]=values.get(exponent,0)+int(coefficient)
    return laurent(values)




class Sequence:
    """Memoized exact sequence. J uses colors N>=1; C uses indices k>=0."""
    def __init__(self, name, evaluator, *, start=0, values=None, knot=None, operator_class=None):
        self.name, self.start, self.knot = name, start, knot
        self.operator_class = operator_class
        self._evaluator = evaluator
        self._values = {integer(n, minimum=start): laurent(v) for n, v in (values or {}).items()}

    def __call__(self, n):
        n = integer(n, minimum=self.start)
        if n not in self._values:
            value = self._evaluator(n)
            self._values[n] = laurent(value) if self.operator_class in ('A','H') else value
        return self._values[n]

    def __getitem__(self, n):
        return self(n)

    def values(self, start=None, stop=None):
        """Exact values on [start, stop); values(stop) starts at the natural first index."""
        if stop is None:
            start, stop = self.start, start
        start = self.start if start is None else integer(start, minimum=self.start)
        stop = integer(stop, minimum=start)
        return [self(n) for n in range(start, stop)]

    def guess(self, *, method='auto', terms=32, max_order=6, max_degree=0,
              max_terms=None, primes=3, workers=1, max_points=8000,
              timeout=None, verbose=False, kernel_backend=None):
        """Guess a recurrence for this sequence, in public E,Q coordinates.

        auto uses the stored modular Jones engine for a named knot with saved
        Jones values and a presentation; otherwise it uses exact sequence values.
        modular requests that engine explicitly; values uses `terms` exact values.
        max_terms optionally lets modular detection grow beyond its initial data.
        max_degree=0 lets the available terms determine the Q-degree search bound.
        kernel_backend can select Hologuess flint or numpy.
        Modular evaluations and kernel solves are cached. The returned operator
        is a guess; annihilation and minimality are separate checks.
        """
        if method not in ('auto', 'modular', 'values'):
            raise ValueError("method must be 'auto', 'modular', or 'values'.")
        count=integer(terms,'terms',2)
        options=dict(terms=count,max_order=integer(max_order,'max_order',1),
            max_degree=integer(max_degree,'max_degree',0),
            max_terms=0 if max_terms is None else integer(max_terms,'max_terms',count),
            primes=integer(primes,'primes',2),workers=integer(workers,'workers',1),
            max_points=integer(max_points,'max_points',2),verbose=bool(verbose),
            kernel_backend=kernel_backend)
        knot=self.knot
        native=(knot is not None and knot._descriptor['type']=='name'
                and knot._sequences.get(self.operator_class) is self)
        if native and knot.database.is_file():
            with sqlite3.connect(knot.database.as_uri()+'?mode=ro',uri=True) as db:
                native=bool(db.execute('SELECT 1 FROM honest WHERE knot=? AND n=1',
                                       (knot.name,)).fetchone())
                row=db.execute('SELECT meta FROM knot_meta WHERE knot=? ORDER BY id DESC LIMIT 1',
                               (knot.name,)).fetchone()
                native=native and bool(row and json.loads(row[0]).get('word'))
        else:
            native=False
        if method=='modular' and not native:
            raise _backend.MissingDataError('Modular guessing needs a named knot with stored Jones values and its presentation. Use method="values" for this sequence.')
        selected=self.operator_class or 'A'
        if native and method!='values':
            payload=knot._payload(method='modular',operator_class=selected,**options)
        else:
            if max_terms is not None:
                raise ValueError('max_terms applies to modular guessing; values uses exactly terms values.')
            payload=dict(method='values',values=[wire_laurent(self(n+self.start))
                                                for n in range(count)],**options)
        result=_backend.call('guess',payload,timeout=timeout,verbose=verbose)
        if result['record'] is None:
            raise _backend.MissingDataError('No candidate found within the requested data and search bounds.')
        record=copy.deepcopy(result['record'])
        # The solver numbers its first value zero. Stored A records number J(1)
        # zero too; from_record already removes one Q power for that convention.
        for row in record['coefficients']:
            row[2]+=row[1]*((1 if selected=='A' else 0)-self.start)
        op=Operator.from_record(record,operator_class=selected,knot=knot)
        op._metadata.update(status='guessed',search=result['info'],sequence=self.name,
                            sequence_start=self.start,method=payload['method'])
        return op

    def __repr__(self):
        return f'{self.name} (exact sequence, index >= {self.start}; {len(self._values)} cached values)'

    def _latex_(self):
        symbol, _, label = self.name.partition('_')
        return symbol + r'_{\mathrm{' + label.replace('_', r'\_') + r'}}(n),\quad n\ge ' + str(self.start)

    def _repr_latex_(self): return '$' + self._latex_() + '$'


class OperatorApplication(Sequence):
    """A lazy residual retaining the operator and the function it acts on."""
    def __init__(self, operator, function):
        self.operator=Operator(operator)
        self.function=function
        name=getattr(function,'name',getattr(function,'__name__','f'))
        super().__init__(f'({operator.operator_class} {name})',
                         lambda n:self.operator(self.function,n),
                         start=getattr(function,'start',0))

    def certify_minimality(self, *, backend='auto', specialization=2, start=None,
                          workspace=None, timeout=None, max_degree=None, verbose=False):
        """Check minimality of this operator for this function, assuming it annihilates it.

        Use L(f).certify_minimality(). Calling L(f)(n) still evaluates (Lf)(n).
        backend selects 'auto', 'ore-specialized', or 'qhyper'; specialization
        selects q=2, 3 or 5. start defaults to f.start or zero. workspace,
        timeout, max_degree and verbose are optional computation settings.
        """
        return self.operator._certify_minimality(self.function,backend=backend,
            specialization=specialization,start=start,workspace=workspace,
            timeout=timeout,max_degree=max_degree,verbose=verbose)


class Certificate:
    """A result with explicit scope. Never infer success from truthiness."""
    def __init__(self, data):
        self._data = copy.deepcopy(data)

    @property
    def status(self): return self._data['status']
    @property
    def verified(self): return self.status == 'certified'
    @property
    def scope(self): return self._data.get('scope', '')
    @property
    def path(self): return self._data.get('path')
    @property
    def details(self): return copy.deepcopy(self._data)

    def __bool__(self):
        raise TypeError('Use certificate.verified or certificate.status explicitly.')

    def __repr__(self):
        if self._data.get('kind')=='Minimality':
            from ._minimality import checked_lines
            return '\n'.join([f'Minimality assuming annihilation: {self.status}',
                              *checked_lines(self._data)])
        return f"{self._data.get('kind', 'Certificate')}: {self.status}" + (
            '\n'+self._data['reason'] if self._data.get('reason') else '')

    def _repr_html_(self):
        if self._data.get('kind')=='Minimality':
            return '<pre>'+html.escape(repr(self))+'</pre>'
        color = '#247542' if self.verified else '#8b5a00'
        reason=('<br>'+html.escape(self._data['reason'])) if self._data.get('reason') else ''
        return f'<div><strong style="color:{color}">{html.escape(self._data.get("kind", "Certificate"))}: {html.escape(self.status)}</strong>{reason}</div>'

    def minimal_operator(self):
        raw = self._data.get('final_operator')
        if raw is None: raise _backend.MissingDataError('This result contains no final operator.')
        if 'public_coefficients' in self._data:
            return Operator([read_coefficient(c) for c in self._data['public_coefficients']],
                            operator_class=self._data.get('operator_class','A'))
        return Operator.from_record(raw, operator_class=self._data.get('operator_class', 'A'))


class Operator:
    """An exact Ore operator in public coordinates EQ=qQE.

    Coefficient lists are ordered by E-degree. Dictionary keys (b,j,e)
    describe c*q^e*Q^j*E^b in public coordinates, not database coordinates.
    """
    def __init__(self, coefficients, *, operator_class=None, knot=None):
        field, q, Q, algebra = rings()
        selected=operator_class or (coefficients.operator_class if isinstance(coefficients, Operator) else 'A')
        self.operator_class, self.knot = kind(selected), knot
        self._stored = None
        self._metadata = {}
        if isinstance(coefficients, Operator):
            if coefficients.operator_class != self.operator_class:
                raise ValueError('Operator classes differ; explicitly supply coefficients to reinterpret them.')
            if self.knot is None: self.knot=coefficients.knot
            coefficients = coefficients.coefficients()
        elif (hasattr(coefficients, 'parent') and hasattr(coefficients, 'list')
              and coefficients.parent().variable_names() == ('E',)
              and coefficients.parent().is_commutative()):
            coefficients = coefficients.list()
        if isinstance(coefficients, dict):
            out = [field(0)]*(1+max((integer(k[0], 'E degree') for k in coefficients), default=0))
            for (b, j, e), c in coefficients.items():
                out[integer(b, 'E degree')] += field(c)*q**integer(e,'q exponent',None)*Q**integer(j,'Q exponent',None)
        elif hasattr(coefficients, 'order') and hasattr(coefficients, 'list'):
            # Coercion rejects incompatible coefficient variables or Ore relations.
            try:
                source=coefficients.parent()
                if source.ngens() != 1 or source.gen()*source(Q) != source(q*Q)*source.gen():
                    raise ValueError('The source Ore relation differs.')
                out = list(algebra(coefficients).list())
            except (TypeError, ValueError) as exc:
                raise ValueError('Use an Ore operator with E*Q=q*Q*E and coefficient variables q,Q.') from exc
        elif isinstance(coefficients, (list, tuple)):
            out = [read_coefficient(c) for c in coefficients]
        else:
            out = [read_coefficient(coefficients)]
        while out and not out[-1]: out.pop()
        self._coefficients = tuple(out)
        self._polynomial = operator_polynomial(self._coefficients)

    @classmethod
    def from_record(cls, record, *, operator_class=None, knot=None):
        record = _backend.json_data(_load_json(record))
        raw = record.get('coefficients', record.get('cells'))
        if not isinstance(raw, list) or not raw:
            raise ValueError('An operator record requires nonempty coefficient rows.')
        selected = kind(operator_class or record.get('kind', 'A'))
        if record.get('kind') is not None and kind(record['kind']) != selected:
            raise ValueError('Record and requested operator classes differ.')
        entries,stored = {},{}
        for row in raw:
            if len(row) != 4 or any(type(v) is not int for v in row):
                raise ValueError('Each operator row must contain four integers [E-degree,Q-degree,q-exponent,coefficient].')
            b, j, e, c = row
            if b < 0: raise ValueError('E degree must be nonnegative.')
            key = (b, j, e-(j if selected == 'A' else 0))
            entries[key] = entries.get(key, 0)+c
            stored[b,j,e]=stored.get((b,j,e),0)+c
        result = cls(entries, operator_class=selected, knot=knot)
        if not result._coefficients or record.get('order', result.order()) != result.order():
            raise ValueError('Declared operator order differs from its nonzero coefficients.')
        result._stored = copy.deepcopy(record)
        result._stored['coefficients'] = [[*key,c] for key,c in sorted(stored.items()) if c]
        result._stored.pop('cells',None)
        result._metadata = {k: copy.deepcopy(v) for k, v in record.items() if k not in ('coefficients', 'cells')}
        return result

    @classmethod
    def from_database(cls, knot, operator_class='A', *, revision=None, database=None):
        knot = knot if isinstance(knot, Knot) else Knot(knot, operator_db=database)
        return knot.operator(operator_class, revision=revision, database=database)

    def order(self): return len(self._coefficients)-1
    def coefficients(self): return tuple(self._polynomial.list())
    def __getitem__(self, degree):
        degree = integer(degree, 'E degree')
        if degree > self.order(): raise IndexError('E degree exceeds the operator order.')
        return self._polynomial[degree]
    def coefficient(self, degree):
        """Optional coefficient view with summary and JSON serialization helpers."""
        degree = integer(degree, 'E degree')
        if degree > self.order(): raise IndexError('E degree exceeds the operator order.')
        return Coefficient(self._coefficients[degree], indices=(degree,))
    def polynomial(self):
        """Native Sage normal-form polynomial in E over Q-polynomials in q."""
        return self._polynomial
    def _sage_(self): return self.polynomial()
    @property
    def metadata(self): return copy.deepcopy(self._metadata)
    def op(self): return rings()[3](list(self._coefficients))

    def __call__(self, sequence, n=None):
        """Apply to a function lazily, or evaluate its image at one integer.

        Laurent-valued results are returned as native Sage Laurent polynomials;
        rational operator coefficients may instead produce rational functions.
        """
        if not callable(sequence): raise TypeError('Expected a callable sequence, such as K.J() or K.C().')
        if n is None:
            return OperatorApplication(self,sequence)
        n = integer(n, minimum=getattr(sequence, 'start', 0))
        from sage.all import LaurentPolynomialRing, QQ
        ring = LaurentPolynomialRing(QQ, 'q')
        field = ring.fraction_field()
        q = field.gen()
        total = field(0)
        for b, a in enumerate(self._coefficients):
            if not a: continue
            numerator = a.numerator()(q, q**n)
            denominator = a.denominator()(q, q**n)
            if not denominator: raise ZeroDivisionError(f'Operator coefficient has a pole at index {n}.')
            total += field(numerator)/field(denominator) * field(sequence(n+b))
        try:
            return ring(total)
        except (TypeError, ValueError):
            return total

    def _binary(self, other, operation):
        if isinstance(other, Operator):
            if other.operator_class != self.operator_class: raise ValueError('Operator classes differ.')
            other = other.op()
        elif hasattr(other, 'order') and hasattr(other, 'list'):
            other = Operator(other, operator_class=self.operator_class).op()
        return Operator(operation(self.op(), other), operator_class=self.operator_class, knot=self.knot)
    def __add__(self, other): return self._binary(other, lambda a,b: a+b)
    def __radd__(self, other): return self+other
    def __sub__(self, other): return self._binary(other, lambda a,b: a-b)
    def __rsub__(self, other): return -self+other
    def __mul__(self, other): return self._binary(other, lambda a,b: a*b)
    def __rmul__(self, other): return self._binary(other, lambda a,b: b*a)
    def __neg__(self): return Operator(-self.op(), operator_class=self.operator_class, knot=self.knot)
    def __pow__(self, exponent): return Operator(self.op()**integer(exponent, 'power'), operator_class=self.operator_class, knot=self.knot)

    def _record(self):
        """Clear a common coefficient denominator without changing the zero set."""
        if self._stored is not None: return copy.deepcopy(self._stored), rings()[0](1)
        if not self._coefficients: raise ValueError('The zero operator cannot be a minimality candidate.')
        from sage.all import lcm
        field, q, Q, _ = rings()
        shift = q*Q if self.operator_class == 'A' else Q
        coeff = [field(a.numerator()(q,shift))/field(a.denominator()(q,shift)) for a in self._coefficients]
        common = lcm([a.denominator() for a in coeff])
        polys = [field.ring()(a*common) for a in coeff]
        scale = lcm([c.denominator() for p in polys for c in p.coefficients()] or [1])
        rows = [[b,int(j),int(e),int(c*scale)] for b,p in enumerate(polys) for (e,j),c in sorted(p.dict().items())]
        return {'order': self.order(), 'coefficients': rows}, field(common)*scale

    def _display_summary(self, style):
        formula = (rf'\sum_{{i=0}}^{{{self.order()}}} a_i(Q,q)E^i'
                   if style == 'latex' else f'sum_{{i=0}}^{{{self.order()}}} a_i(Q,q) E^i')
        return instruction(formula, 'Inspect operator[i] for an individual coefficient in Q and q.', style)

    def summary(self, *, style='unicode'):
        """Explicitly request the sum over indexed E-coefficients."""
        if style not in ('unicode', 'ascii', 'EQ', 'latex'): raise ValueError('Unknown display style.')
        return self._display_summary(style) if self._coefficients else '0'

    def pretty(self, *, style='unicode', max_terms=None, max_chars=None):
        """Native Sage printing, unrestricted unless limits are supplied."""
        if style not in ('unicode', 'ascii', 'EQ', 'latex'): raise ValueError('Unknown display style.')
        if not self._coefficients: return '0'
        if not fits(self._coefficients, max_terms, max_chars):
            return self._display_summary(style)
        from sage.all import latex
        text = latex(self.polynomial()) if style == 'latex' else str(self.polynomial())
        if max_chars is not None and len(text) > max_chars:
            return self._display_summary(style)
        return text

    def __repr__(self): return repr(self.polynomial())
    def _latex_(self): return self.pretty(style='latex')
    def _repr_latex_(self): return '$' + self._latex_() + '$'

    def _target(self, knot, operator_class):
        target = knot or self.knot
        if not isinstance(target, Knot):
            if target is None: raise ValueError('Supply knot=K, or construct the operator through K.operator().')
            target = Knot(target)
        if operator_class is not None and kind(operator_class) != self.operator_class:
            raise ValueError('operator_class conflicts with the operator convention.')
        return target

    def certify_annihilation(self, knot=None, *, operator_class=None, timeout=None, verbose=False):
        """Certify that this operator annihilates its knot's J or C sequence.

        Operators loaded through K.operator() or K.peripheral_operator()
        already retain K, so L.certify_annihilation() needs no arguments.
        For an independently constructed operator, supply knot=K.
        timeout and verbose optionally control the computation worker.
        """
        if not self._coefficients:
            return Certificate({'kind':'Annihilation','status':'certified','scope':'The zero operator annihilates every sequence.','lean_checked':False})
        target = self._target(knot, operator_class)
        record, multiplier = self._record()
        result=_backend.call('annihilation', target._payload(record=record,
            operator_class=self.operator_class, independent_j2=wire_laurent(target.J()(2))
            if self.operator_class=='A' else None), timeout=timeout, verbose=verbose)
        if result['status']=='certified' and record['order']>0:
            from ._jones_evaluation import recurrence_groups
            target._recurrences[self.operator_class] = recurrence_groups(record)
        return self._certification_result(result,multiplier)

    def _certification_result(self, result, multiplier):
        if multiplier != 1:
            result['cleared_coefficient_denominator']=str(multiplier)
            result['scope']+=' The original rational operator is interpreted where its coefficients are defined.'
        return Certificate(result)

    def _certify_minimality(self, sequence, *, backend='auto', specialization=2,
                           start=None, workspace=None, timeout=None, max_degree=None,
                           verbose=False):
        if backend not in ('auto', 'ore-specialized', 'qhyper'):
            raise ValueError('Unknown minimality backend.')
        specialization=integer(specialization,'specialization',2)
        if specialization not in (2,3,5): raise ValueError('specialization must be 2, 3 or 5.')
        if max_degree is not None: max_degree=integer(max_degree,'max_degree',0)
        offset=integer(getattr(sequence,'start',0) if start is None else start,'start')
        from sage.all import PolynomialRing, QQ
        scalar=PolynomialRing(QQ,'q').fraction_field()
        field,q,Q,_=rings()
        normalized=Operator([field(a.numerator()(q,q**offset*Q))/
                             field(a.denominator()(q,q**offset*Q))
                             for a in self._coefficients],operator_class='H')
        record,multiplier=normalized._record()
        values={str(i):str(scalar(sequence(i+offset))) for i in range(max(8,self.order()+2))}
        tag=hashlib.sha256(json.dumps([record,values,offset],sort_keys=True).encode()).hexdigest()[:16]
        owner=getattr(sequence,'knot',None)
        directory=(owner.workspace if isinstance(owner,Knot) else
                   _backend.root()/'out/notebooks/minimality'/tag)
        if workspace is not None: directory=Path(workspace).expanduser().resolve()
        payload=dict(descriptor={'type':'sequence','name':getattr(sequence,'name','f')},
            workspace=str(directory),record=record,values=values,generic_sequence=True,
            index_start=offset,operator_class=self.operator_class,backend=backend,
            specialization=specialization,assume_annihilation=True,max_degree=max_degree)
        result=_backend.call('minimality',payload,timeout=timeout,verbose=verbose)
        return self._certification_result(result,multiplier)


class Knot:
    """Lazy knot descriptor, using SnapPy-style names and explicit data constructors."""
    def __init__(self, specification, *, database=None, operator_db=None, workspace=None):
        if not isinstance(specification, str) or not specification.strip():
            raise ValueError('Use a knot name or a SnapPy-style specification; explicit data has named constructors.')
        specification = specification.strip()
        self.name = specification[1:] if re.fullmatch(r'K\d+_\d+', specification) else specification
        self._descriptor = {'type':'name','specification':specification,'name':self.name}
        self.database = Path(database or _backend.root()/'out/jonesrec.sqlite').expanduser().resolve()
        self.operator_db = Path(operator_db or _backend.root()/'out/jonesrec_ops.sqlite').expanduser().resolve()
        tag = hashlib.sha256(json.dumps(self._descriptor,sort_keys=True).encode()).hexdigest()[:12]
        self._default_workspace = workspace is None
        self.workspace = Path(workspace or _backend.root()/'out/notebooks'/tag).expanduser().resolve()
        self._sequences, self._matrices = {}, None
        self._recurrences = {}
        self._supplied, self._receipt = {}, None

    def _set_descriptor(self, descriptor):
        self._descriptor=descriptor
        if self._default_workspace:
            tag=hashlib.sha256(json.dumps(descriptor,sort_keys=True).encode()).hexdigest()[:12]
            self.workspace=(_backend.root()/'out/notebooks'/tag).resolve()

    @classmethod
    def from_database(cls, name, **kwargs):
        result = cls(name, **kwargs)
        if not result.database.is_file() and not result.operator_db.is_file():
            raise _backend.MissingDataError('Neither the sequence database nor the operator database exists.')
        return result

    @classmethod
    def from_braid(cls, word, strands=None, *, name=None, **kwargs):
        letters = [integer(x,'braid generator',None) for x in word]
        if any(x == 0 for x in letters): raise ValueError('Braid generators cannot be zero.')
        strands = integer(strands if strands is not None else max(map(abs,letters),default=0)+1, 'strands', 1)
        if any(abs(x)>=strands for x in letters): raise ValueError('Braid generator is outside the strand range.')
        permutation=list(range(strands))
        for letter in letters:
            i=abs(letter)-1
            permutation[i],permutation[i+1]=permutation[i+1],permutation[i]
        seen=set();i=0
        while i not in seen:
            seen.add(i);i=permutation[i]
        if len(seen)!=strands: raise ValueError('The braid closure has multiple components; Knot requires one.')
        result = cls(name or 'braid:'+str(letters), **kwargs)
        result._set_descriptor({'type':'braid','name':result.name,'word':letters,'strands':strands})
        return result

    @classmethod
    def from_two_bridge(cls, p, m, *, name=None, **kwargs):
        from math import gcd
        p,m = integer(p,'p',3),integer(m,'m',1)
        if p%2 != 1 or m>=p or gcd(p,m)!=1: raise ValueError('Require odd p>=3 and 0<m<p coprime to p.')
        result = cls(name or f'b({p},{m})', **kwargs)
        result._set_descriptor({'type':'two_bridge','name':result.name,'presentation':[p,m]})
        return result

    @classmethod
    def two_bridge(cls, p, q, *, name=None, **kwargs):
        """Construct b(p,q) in Lê's convention: coprime odd 0 < q < p."""
        q=integer(q,'q',1)
        if q%2!=1:
            raise ValueError("Lê's two-bridge diagram convention requires odd q.")
        return cls.from_two_bridge(p,q,name=name,**kwargs)

    def basis_length(self):
        """Number of basis elements 1,y,... for this two-bridge presentation."""
        if self._descriptor['type']=='two_bridge':
            p=self._descriptor['presentation'][0]
        else:
            from jonesrec.visualization._diagram_cache import ArtifactCache,family_binding,named_binding
            named=named_binding(self,'U',0) is not None
            if named:
                cache=ArtifactCache(self.operator_db)
                family=cache.get('DIAGRAM_FAMILY',family_binding(self.name))
                if family is not None:return int(family['rank'])
            p=self.plot_diagrams(basis=0).data['presentation'][0]
            if named:
                cache.compute('DIAGRAM_FAMILY',family_binding(self.name),lambda:{'rank':(int(p)+1)//2})
        return (int(p)+1)//2

    def is_two_bridge(self, *, timeout=None):
        """Recognize a named knot with the box constructor's two-bridge test."""
        if self._descriptor['type']=='two_bridge':return True
        if self._descriptor['type']!='name':
            raise NotImplementedError('Two-bridge recognition is available for named knots and explicit two-bridge presentations.')
        if not hasattr(self,'_two_bridge_status'):
            from ._cache import ArtifactCache
            binding={'schema':'box-model-support-v1','descriptor':self._descriptor}
            self._two_bridge_status=ArtifactCache(self.operator_db).compute(
                'BOX_MODEL_SUPPORT',binding,
                lambda:_backend.call('two_bridge_status',self._payload(),timeout=timeout))
        return bool(self._two_bridge_status['two_bridge'])

    def _require_box_model(self, method, *, timeout=None):
        if self._descriptor['type']=='name' and not self.is_two_bridge(timeout=timeout):
            raise NotImplementedError(
                f'{self.name} is not a two-bridge knot. {method}() is not implemented for this knot.')

    def animate_slide(self, fixed='left', *, show_knot=False, show_strands=False, show_gamma=False,
                      gamma_width=None, gamma_height=None, a1_width=None, a1_depth=None, record_view=False, three_views=False,
                      colors=None, timeout=None):
        """Collapse onto the left or right boundary arc in an interactive Sage box.

        Set show_knot=True to mark the core arc from 0 to 0′ and both joins on the whole knot.
        Set show_strands=True to draw just the two vertical knot segments when the whole knot is hidden.
        Set show_gamma=True to draw the inserted basis loop around those segments.
        In box units, gamma_width and gamma_height are its x and y spans.
        a1_width sets the y span between the two lower bends of the common connector.
        a1_depth is their vertical drop below its fixed endpoints. Omit sizes for the original geometry.
        record_view=True shows a fixed cut plane and its numbered intersections.
        three_views=True shows the selected closure, its live camera projection, and the planar Morse word.
        colors accepts left, right, connector, ribbon, strings, knot, u and gamma.
        """
        from jonesrec.visualization.slides._slide_animation import slide_animation
        if record_view and three_views:
            raise ValueError("Choose either the fixed 3D cut or the three-panel planar sweep.")
        fixed = {'teal': 'left', 'purple': 'right'}.get(fixed, fixed)
        if fixed not in ('left', 'right'):
            raise ValueError("fixed must be 'left' or 'right'")
        if not hasattr(self, '_slide_ribbon'):
            presentation = self.plot_diagrams(timeout=timeout).data['presentation']
            self._slide_ribbon = _backend.call('slide_ribbon', {'presentation': presentation}, timeout=timeout)
        return slide_animation(self._slide_ribbon, fixed, colors=colors, show_knot=show_knot,
                               show_strands=show_strands, show_gamma=show_gamma,
                               gamma_width=gamma_width, gamma_height=gamma_height,
                               a1_width=a1_width, a1_depth=a1_depth,
                               record_knot=self.name if record_view or three_views else None,
                               three_views=three_views)

    def slide_morse_word(self, recording=None, *, view=None, side='left', fusion_tree=False, timeout=None):
        """Compile a recording, or find an insertion cut with view='side'.

        The side view rotates about z and certifies the consecutive strands
        piercing gamma's disk. The right word is in forward sweep order.
        The returned instructions retain a block_loop marker at the cut.
        You can also load a marked cut downloaded from the three-panel viewer.
        Set fusion_tree=True to draw the composed local fusion vertices.
        """
        if view is not None:
            if view != 'side' or recording is not None or side not in ('left','right'):
                raise ValueError("Use view='side', side='left' or 'right', without a recording.")
            presentation = self.plot_diagrams(timeout=timeout).data['presentation']
            word = _backend.call('slide_side_morse', {'presentation':presentation, 'side':side}, timeout=timeout)
        else:
            if recording is None:
                raise ValueError("Supply a recording or use view='side'.")
            import json
            from pathlib import Path
            record = recording if isinstance(recording, dict) else json.loads(Path(recording).expanduser().read_text())
            if record.get('knot') != self.name:
                raise ValueError('Use a slide view recorded for this knot.')
            if record.get('schema') == 'jonesrec.insertion-cut.v1':
                from .morse_diagram import inserted_view_word
                word = inserted_view_word(record)
            elif record.get('schema') == 'jonesrec.slide-view.v1':
                word = _backend.call('slide_view_morse', {'record': record}, timeout=timeout)
            else:
                raise ValueError('Use a slide recording or a downloaded insertion cut.')
        if fusion_tree:
            from jonesrec.visualization.slides._fusion_tree_word import FusionTreeWord
            return FusionTreeWord(word['instructions'], cut=word['cut']['index'])
        return word

    def plot3D(self, *, basis=0, colors=None, timeout=None):
        """Show the knot in its two-bridge box model."""
        self._require_box_model('plot3D',timeout=timeout)
        return self.plot_diagrams(basis=basis,colors=colors,timeout=timeout).interactive('knot')

    def box_net(self, *, basis=0, format="svg", paper="A4", dpi=150, scale=25, colors=None, face_labels=False, timeout=None):
        """Display a net; face names and seam letters require face_labels=True.

        SVG/PNG/JPEG display inline; PDF provides an A4/letter download link.
        """
        self._require_box_model('box_net',timeout=timeout)
        return self.plot_diagrams(basis=basis,colors=colors,timeout=timeout).net(scale=scale,which='knot',format=format,paper=paper,dpi=dpi,face_labels=face_labels)

    def _peripheral_diagram(self,side,index):
        index=integer(index,'basis index',0)
        length=self.basis_length()
        if index>=length:
            raise IndexError(f'Basis index must be in 0..{length-1}.')
        if not hasattr(self,'_peripheral_diagrams'):self._peripheral_diagrams={}
        key=(side,index)
        if key not in self._peripheral_diagrams:
            from .peripheral_diagram import PeripheralDiagram
            self._peripheral_diagrams[key]=PeripheralDiagram(self,side,index)
        return self._peripheral_diagrams[key]

    def longitude_insertion_cut(self, *, timeout=None):
        """Return the raw §2.4 longitude word, marked at the disk of γ."""
        from .morse_diagram import MorseSplit
        data = _backend.call('longitude_insertion_word', self._payload(), timeout=timeout)
        return MorseSplit({'side':'U', 'diagram':data}, title=f'{self.name} longitude')

    def longitude(self, i):
        """The longitude insertion together with i parallel basis loops γ."""
        return self._peripheral_diagram('U',i)

    def longitude_plus_meridian(self, i):
        """The slope-one insertion together with i parallel basis loops γ."""
        return self._peripheral_diagram('V',i)

    @classmethod
    def from_pd(cls, crossings, *, name=None, **kwargs):
        return cls('PD:'+repr([list(row) for row in crossings]), **kwargs) if name is None else cls.from_data(
            name, specification='PD:'+repr([list(row) for row in crossings]), **kwargs)

    @classmethod
    def from_data(cls, name, *, jones=None, habiro=None, peripheral=None, trace=None,
                  specification=None, **kwargs):
        result = cls(specification or name, **kwargs)
        result.name = name; result._descriptor['name'] = name
        result._descriptor['type'] = 'supplied' if specification is None else 'name'
        result._set_descriptor(result._descriptor)
        for label,value in [('A',jones),('H',habiro)]:
            if value is not None:
                start = 1 if label=='A' else 0
                if callable(value): evaluator,values=value,{}
                else:
                    values = value if isinstance(value,dict) else dict(enumerate(value,start))
                    def evaluator(n, label=label): raise _backend.MissingDataError(f'No supplied {label} value at index {n}.')
                result._sequences[label] = Sequence(f'{"J" if label=="A" else "C"}_{name}',evaluator,
                    start=start,values=values,knot=result,operator_class=label)
        if peripheral is not None:
            data=_load_json(peripheral)
            matrices=data.get('source',data)
            for key in ('U','V'):
                if key in matrices:
                    rows=matrices[key].rows() if hasattr(matrices[key],'rows') else matrices[key]
                    matrices[key]=[[str(c) for c in row] for row in rows]
            result._supplied['peripheral']=data
        if trace is not None: result._supplied['trace']=_load_json(trace)
        return result

    @classmethod
    def from_receipt(cls, path, **kwargs):
        receipt = _load_json(path)
        name = receipt['design'].get('knot',receipt['design'].get('geometry',{}).get('knot'))
        if not name: raise ValueError('Receipt has no knot identity.')
        result = cls(name, **kwargs)
        result._receipt = str(Path(path).expanduser().resolve())
        return result

    def _payload(self, **extra):
        return dict(descriptor=copy.deepcopy(self._descriptor), database=str(self.database),
            operator_db=str(self.operator_db), workspace=str(self.workspace),
            receipt=self._receipt, supplied=copy.deepcopy(self._supplied), **extra)

    def _honest(self):
        if self._descriptor['type']!='name' or not self.database.is_file(): return {},{}
        with sqlite3.connect(self.database.as_uri()+'?mode=ro',uri=True) as db:
            values=db.execute('SELECT n,value FROM honest WHERE knot=? AND n<=2 ORDER BY n',(self.name,)).fetchall()
            row=db.execute('SELECT meta FROM knot_meta WHERE knot=? ORDER BY id DESC LIMIT 1',(self.name,)).fetchone()
        return {n:_stored_laurent(value) for n,value in values}, json.loads(row[0]) if row else {}

    def _stored_jones(self, first, stop):
        if self._descriptor['type'] != 'name' or not self.database.is_file():
            return {}
        with sqlite3.connect(self.database.as_uri()+'?mode=ro', uri=True) as db:
            rows = db.execute('SELECT n,value FROM honest WHERE knot=? AND n>=? AND n<?',
                              (self.name, first, stop)).fetchall()
        return {n: _stored_laurent(value) for n, value in rows}

    def _sequence_recurrence(self, label):
        from ._jones_evaluation import recurrence_groups
        if label not in self._recurrences:
            groups = None
            if label=='A' and self._receipt:
                proof = _load_json(self._receipt)
                record = proof['design']['stored_A']
                if record['order']>0 and proof.get('stored_A_in_Ann_J') is True:
                    groups = recurrence_groups(record)
            if groups is None and self._descriptor['type'] == 'name' and self.operator_db.is_file():
                with sqlite3.connect(self.operator_db.as_uri()+'?mode=ro', uri=True) as db:
                    row = db.execute("""SELECT ord,coeffs FROM ops
                        WHERE knot=? AND kind=? AND valid=1 AND ord>0
                        ORDER BY ord,terms,id DESC LIMIT 1""",
                        (self.name, 'A' if label=='A' else 'C')).fetchone()
                if row:
                    groups = recurrence_groups(dict(order=row[0], coefficients=json.loads(row[1])))
            self._recurrences[label] = groups
        return self._recurrences[label]

    def _extend_sequence(self, label, n, values, habiro_seeds):
        from ._jones_evaluation import habiro_value, recurrence_step
        groups = self._sequence_recurrence(label)
        if not groups:
            raise _backend.MissingDataError(f'No usable stored or certified {label} operator for {self.name}.')
        order = len(groups)-1
        start = int(label == 'A')
        if label=='A':
            first, stop = (start, start+order) if n<start+order else (n-order,n)
            if not all(i in values for i in range(first,stop)):
                for i, value in self._stored_jones(first,stop).items():
                    values.setdefault(i, value)
        else:
            for i in range(order):
                if i in habiro_seeds:
                    values.setdefault(i, habiro_seeds[i])
            if any(i not in values for i in range(order)):
                stored = self._stored_jones(1, order+1)
                for i in range(order):
                    if i not in values:
                        if i+1 not in stored:
                            break
                        values[i] = laurent(habiro_value(stored[i+1], [values[j] for j in range(i)]))
        if n < start+order and n in values:
            return values[n]
        available = set(values)
        if label=='A' and not all(i in available for i in range(n-order,n)):
            if self._descriptor['type']=='name' and self.database.is_file():
                with sqlite3.connect(self.database.as_uri()+'?mode=ro', uri=True) as db:
                    available.update(i for i, in db.execute(
                        'SELECT n FROM honest WHERE knot=? AND n<?', (self.name,n)))
        window = next((end for end in sorted((i for i in available if i<n), reverse=True)
                       if end>=start+order-1 and all(i in available for i in range(end-order+1, end+1))), None)
        if window is None:
            raise _backend.MissingDataError(f'Missing {order} consecutive seeds for the {label} operator at index {n}.')
        if label=='A' and not all(i in values for i in range(window-order+1,window+1)):
            for i, value in self._stored_jones(window-order+1,window+1).items():
                values.setdefault(i, value)
        for i in range(window+1, n+1):
            if i in values:
                continue
            try:
                result = recurrence_step(i, groups, [values[j].dict() for j in range(i-order,i)],
                                         index_origin=start)
            except ArithmeticError as exc:
                raise ArithmeticError(f'The {label} operator cannot extend {self.name} at index {i}: {exc}') from exc
            values[i] = laurent(result)
        return values[n]

    def _evaluation_sequence(self, label, engine):
        from ._jones_evaluation import closed_form, formula_for, habiro_values, habiro_value
        if engine not in ('auto', 'operator', 'closed formula', 'fusion'):
            raise ValueError("engine must be 'auto', 'operator', 'closed formula', or 'fusion'.")
        key = label if engine=='auto' else (label, engine)
        if key in self._sequences:
            return self._sequences[key]
        is_jones = label=='A'
        seeds = {}
        if not is_jones and self._descriptor['type']=='name' and self.database == _backend.root()/'out/jonesrec.sqlite':
            seeds = {int(i): laurent(v) for i,v in habiro_values().get(self.name, {}).items()}
        # Keep forced recurrence seeds separate from the default cache. An auto
        # value obtained by fallback must not bypass a forced recurrence step.
        operator_values = {}
        inverse = []

        def evaluate(n):
            values = sequence._values if engine=='auto' else operator_values
            if engine=='auto' and is_jones:
                stored = self._stored_jones(n,n+1)
                if stored:
                    return stored[n]
            if engine in ('auto', 'operator'):
                try:
                    return self._extend_sequence(label, n, values, seeds)
                except (_backend.MissingDataError, ArithmeticError):
                    if engine=='operator':
                        raise
            if not is_jones:
                jones = self.J(engine=engine)
                while len(inverse)<=n:
                    i = len(inverse)
                    if engine=='auto' and i in values:
                        inverse.append(values[i])
                    else:
                        value = laurent(habiro_value(jones(i+1), inverse))
                        inverse.append(value)
                        if engine=='auto':
                            values[i] = value
                return inverse[n]
            if engine in ('auto', 'closed formula'):
                if not hasattr(self, '_evaluation_formula'):
                    initial, _ = self._honest()
                    self._evaluation_formula = formula_for(self._descriptor, initial.get(2))
                    if self._evaluation_formula is None and self._descriptor['type'] in ('name','braid'):
                        identified = _backend.call('identify_jones_formula', self._payload(
                            independent_j2=wire_laurent(initial[2]) if 2 in initial else None))
                        if identified:
                            self._evaluation_formula = identified
                if self._evaluation_formula:
                    spec, reflection = self._evaluation_formula
                    try:
                        return laurent({reflection*i:c for i,c in closed_form(n,spec).items()})
                    except ArithmeticError:
                        if engine=='closed formula':
                            raise
                elif engine=='closed formula':
                    raise _backend.MissingDataError(f'No closed Jones formula for {self.name}.')
            if not hasattr(self, '_fusion_presentation'):
                self._fusion_presentation = self._honest()[1]
            return laurent(_backend.call('jones',self._payload(index=n,presentation=self._fusion_presentation)))

        title = 'J' if is_jones else 'C'
        sequence = Sequence(f'{title}_{self.name}', evaluate, start=int(is_jones),
                            values=seeds if engine=='auto' else None, knot=self, operator_class=label)
        self._sequences[key] = sequence
        return sequence

    def J(self, *, engine='auto'):
        """Reduced colored Jones sequence J(n), for n >= 1.

        Auto reads stored values, then tries a recurrence, a closed formula,
        and fusion. Explicit engines evaluate by the requested method.
        """
        return self._evaluation_sequence('A', engine)

    def C(self, *, engine='auto'):
        """Habiro coefficients C(k), for k >= 0, with the same engine choices as J.

        The closed formula and fusion engines compute C by cyclotomic inversion
        of the Jones values from that engine.
        """
        return self._evaluation_sequence('H', engine)

    def operator(self, operator_class='A', *, revision=None, database=None):
        selected=kind(operator_class); path=Path(database or self.operator_db).expanduser().resolve()
        if self._receipt and revision is None and selected=='A':
            record=_load_json(self._receipt)['design']['stored_A']
            return Operator.from_record(record,operator_class=selected,knot=self)
        if not path.is_file(): raise _backend.MissingDataError(f'Operator database does not exist: {path}')
        with sqlite3.connect(path.as_uri()+'?mode=ro',uri=True) as db:
            db.row_factory=sqlite3.Row
            sql="SELECT * FROM ops WHERE knot=? AND kind=?"
            args=[self.name,'C' if selected=='H' else 'A']
            if revision is not None: sql+=' AND id=?';args.append(integer(revision,'revision',1))
            row=db.execute(sql+' ORDER BY valid DESC,ord,terms,id DESC LIMIT 1',args).fetchone()
        if row is None: raise _backend.MissingDataError(f'No stored {selected} operator for {self.name}.')
        return Operator.from_record({'order':row['ord'],'coefficients':json.loads(row['coeffs']),
            'revision':row['id'],'source':row['source'],'finite_window_valid':bool(row['valid'])},
            operator_class=selected,knot=self)

    def guess(self, operator_class='A', **options):
        """Shortcut for J().guess(**options) or C().guess(**options)."""
        selected=kind(operator_class); sequence=self.J() if selected=='A' else self.C()
        return sequence.guess(**options)

    def _peripheral(self, *, rebuild=False, workers=1, timeout=None, verbose=False, recovery='M', construction='default', projection='first'):
        if projection not in ('first', 'shortest'):
            raise ValueError("projection must be 'first' or 'shortest'.")
        if construction == 'default':
            construction = 'legacy' if self._receipt or self._supplied.get('peripheral') else 'section24'
        if construction not in ('legacy','section24'):
            raise ValueError("construction must be 'default', 'legacy' or 'section24'.")
        if construction=='section24' and (self._receipt or self._supplied.get('peripheral')):
            raise ValueError('section24 constructs peripheral data from a knot diagram.')
        if recovery not in ('M','Q'):
            raise ValueError("recovery must be 'M' or 'Q'.")
        attribute='_q_matrices' if recovery=='Q' else '_matrices'
        if construction=='section24':attribute += '_section24_' + projection
        elif projection!='first':raise ValueError('Projection search requires a geometric construction.')
        if getattr(self,attribute,None) is None or rebuild:
            from ._cache import ArtifactCache,matrix_binding
            payload=self._payload(rebuild=rebuild,
                independent_j2=wire_laurent(self.J()(2)),
                workers=integer(workers,'workers',1))
            if construction=='section24':payload.update(construction=construction, projection=projection)
            if recovery=='Q':payload['recovery']='Q'
            data=ArtifactCache(self.operator_db).get('UV',matrix_binding(payload))
            if data is None:
                data=_backend.call('peripheral',payload,timeout=timeout,verbose=verbose)
            setattr(self,attribute,data)
        return getattr(self,attribute)

    def U(self, **options):
        """The peripheral matrix, with basis images in rows for construction='section24'."""
        value=matrix(self._peripheral(**options)['source']['U'])
        return value.transpose() if options.get('construction')=='section24' else value
    def V(self, **options):
        """The peripheral matrix, with basis images in rows for construction='section24'."""
        value=matrix(self._peripheral(**options)['source']['V'])
        return value.transpose() if options.get('construction')=='section24' else value
    def peripheral_matrix(self, **options):
        data=self._peripheral(**options)
        if data.get('recovery')=='Q':
            from sage.all import matrix as sage_matrix
            from ._algebra import rings
            return sage_matrix(rings()[0],[[read_coefficient(c) for c in row]
                                          for row in data['forward_action']])
        return matrix(data['forward_action'],peripheral=True)

    def plot(self, presentation='standard', *, which='knot', view=None,
             basis=0, context=True, colors=None, face_labels=False, timeout=None, **options):
        """Draw a standard knot, a Jones plat, or Lê's production geometry.

        presentation='standard' returns Sage's usual knot drawing.
        presentation='plat' draws the braid with its Jones cups and caps.
        presentation='le' selects the production knot, U, or V with which.
        For view='net', face_labels=True adds face names and matching letters.
        Standard and plat views return native Sage Graphics objects.
        """
        if presentation=='le':
            if options: raise TypeError('Sage plot options apply to standard and plat views.')
            return self.plot_diagram(which,view=view or '3d',basis=basis,context=context,colors=colors,face_labels=face_labels,timeout=timeout)
        if colors is not None:
            from jonesrec.visualization._colors import resolve_colors
            options.setdefault('color',resolve_colors(colors)['plat'])
        if presentation not in ('standard','plat'):
            raise ValueError("presentation must be 'standard', 'plat', or 'le'.")
        if which!='knot' or view not in (None,'2d') or basis:
            raise ValueError('Use presentation="le" for insertions, basis links, and 3D views.')
        if not hasattr(self,'_presentation_data'): self._presentation_data={}
        if presentation not in self._presentation_data:
            self._presentation_data[presentation]=_backend.call('knot_presentation',
                self._payload(presentation=self._honest()[1], drawing=presentation),timeout=timeout)
        from ._presentations import plot
        return plot(self._presentation_data[presentation],**options)

    def box_nets(self, count=14, *, scale=25, colors=None, face_labels=False, timeout=None):
        """Yield (side, j, net) for lambda and lambda+mu acting on γ^j.

        Each net keeps the original knot as reference. No matrices are computed.
        Face names, seam letters, and fold-back annotations are opt-in.
        """
        self._require_box_model('box_nets',timeout=timeout)
        count=integer(count,'count',1)
        return self.plot_diagrams(basis=count-1,colors=colors,timeout=timeout).net_family(count=count,scale=scale,face_labels=face_labels)

    def plot_diagrams(self, *, style='box', basis=0, context=True, colors=None, timeout=None):
        """Show Lê's two-bridge knot, longitude insertion U, and insertion V.

        The default shows Lê's box with visible faces and far-side depth cues.
        .faces() unfolds the boundary faces; view='3d' permits rotation.
        style='grid' selects the grid and style='production' the raw projection.
        None of these computes U/V matrices.
        basis optionally includes independently placed basis components in the
        insertion panels. A faint knot reference is shown when context=True.
        The result displays as SVG in Sage and supports save('diagrams.svg').
        Currently uses the producer's two-bridge presentations.
        """
        if style not in ('box','grid','production'):
            raise ValueError('style must be "box", "grid", or "production" (raw PL projection).')
        self._require_box_model('plot_diagrams',timeout=timeout)
        count=integer(basis,'basis')
        if style=='grid':
            from jonesrec.visualization.planar._production_grid import ProductionGrid
            if not hasattr(self,'_production_grid_data'):self._production_grid_data={}
            if count not in self._production_grid_data:
                payload=self._payload(basis=count)
                if self._matrices is not None:payload['geometry']=self._matrices['geometry']
                self._production_grid_data[count]=_backend.call('production_grid',payload,timeout=timeout)
            return ProductionGrid(self._production_grid_data[count],context=context,colors=colors)
        from jonesrec.visualization.planar._diagrams import PLDiagrams
        if not hasattr(self,'_diagram_data'):self._diagram_data={}
        if count not in self._diagram_data:
            payload=self._payload(basis=count)
            if self._matrices is not None:payload['geometry']=self._matrices['geometry']
            self._diagram_data[count]=_backend.call('diagram_geometry',payload,timeout=timeout)
        if style=='box':
            from jonesrec.visualization.box._box_diagrams import BoxDiagrams
            return BoxDiagrams(self._diagram_data[count],context=context,colors=colors)
        return PLDiagrams(self._diagram_data[count],context=context,colors=colors)

    def plot_diagram(self, which='knot', *, style='box', view='box', basis=0, context=True, colors=None, face_labels=False, timeout=None):
        """Show Lê's box for 'knot', 'U', or 'V'.

        view='faces' unfolds the knot's box faces; view='3d' returns native
        Sage 3D graphics. view='grid' and view='patch' retain earlier views.
        Net face names and matching letters require face_labels=True.
        """
        self._require_box_model('plot_diagram',timeout=timeout)
        if view=='grid':style='grid';view='2d'
        elif view in ('box','3d','sage3d','net','faces','unfolded'):style='box'
        elif view=='patch':style='production'
        elif which.lower() in ('knot','plat') and style=='grid':style='production'
        diagrams=self.plot_diagrams(style=style,basis=basis,context=context,colors=colors,timeout=timeout)
        if style=='box':return diagrams.panel(which,view=view,face_labels=face_labels)
        return diagrams.panel(which,view=view)

    def peripheral_operator(self, operator_class='A', *, recovery='M', **options):
        """Recover P_J from U,V, or P_C from U.

        Geometric construction takes the first valid gamma cut, simplifies
        relative to that cut (projection='shortest' searches first), and applies the
        meridian algebraically. The forward matrix acts on coordinate columns.

        recovery='Q' substitutes directly in U and V/alpha, without an
        eigenvalue engine, and computes the forward action and its first dependence
        directly over Q(q,Q), in the basis t^(2j)*gamma^j. The default 'M'
        retains eigenvalue extension and subsequent coefficient descent.
        Both return public Q=q^n, E f(n)=f(n+1). Q recovery applies to P_J.
        """
        selected=kind({'J':'A','P_J':'A','P_C':'H'}.get(str(operator_class).upper(),operator_class))
        if recovery not in ('M','Q'):
            raise ValueError("recovery must be 'M' or 'Q'.")
        if recovery=='Q' and selected!='A':
            raise ValueError("recovery='Q' applies to the Jones peripheral operator P_J.")
        from ._cache import ArtifactCache,operator_binding
        data=self._peripheral(recovery=recovery,**options)
        payload=self._payload(matrices=data,operator_class=selected)
        if recovery=='Q':payload['recovery']='Q'
        cache=ArtifactCache(self.operator_db)
        result=cache.get('P_J' if selected=='A' else 'P_C',operator_binding(payload))
        if result is None:
            result=_backend.call('peripheral_operator',payload,timeout=options.get('timeout'),verbose=options.get('verbose',False))
        operator=Operator([read_coefficient(c) for c in result['coefficients']],operator_class=selected,knot=self)
        operator._metadata.update(peripheral=True,derivation=result.get('derivation'),
                                  artifact_db=str(self.operator_db),matrix_artifact=data['artifact_key'])
        if recovery=='Q':
            operator._metadata.update(recovery='Q',coefficient_field=result['coefficient_field'],
                                      basis_change=result['basis_change'])
        return operator

    def __repr__(self): return f'Knot({self.name!r})'
    def _latex_(self): return r'K_{\mathrm{'+self.name.replace('_',r'\_')+'}}'
