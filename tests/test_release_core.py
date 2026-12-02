"""Exercises the Sage checkout without any experiment databases."""
import gzip
import json
from pathlib import Path

from jonesrec import Knot
from jonesrec.api import _stored_laurent
from jonesrec._jones_evaluation import recurrence_groups, recurrence_step
from minimality.inputs import receipt, replay
from minimality.numeric import run
from minimality.sequence import K, qu
from minimality.storage import Store


def test_exact_jones_and_minimality_replay(tmp_path, monkeypatch):
    root = Path(__file__).resolve().parents[1]
    monkeypatch.syspath_prepend(str(root/'aj'))
    with gzip.open(Path(__file__).parent/'fixtures/trefoil_jones.json.gz','rt') as stream:
        jones = {n:_stored_laurent(v) for n,v in json.load(stream)}
    knot = Knot('3_1',database=tmp_path/'missing.sqlite')
    assert [knot.J()(n) for n in range(1,9)] == [jones[n] for n in range(1,9)]
    path = root/'aj/data/stored_A_longitude_3_1_acf512d4a69afd97.json'
    operator, binding, _ = receipt(path)
    groups = recurrence_groups(binding['stored_operator'])
    first = 9-len(groups)+1
    assert recurrence_step(9,groups,[jones[n].dict() for n in range(first,9)]) == jones[9].dict()
    annihilation = replay(path,Store(tmp_path/'replay.sqlite'))
    values = {n-1:sum(K(c)*qu**e for e,c in value.dict().items()) for n,value in jones.items()}
    result = run(operator, values, annihilation, binding, 2)
    assert annihilation['verified']
    assert result['status']=='minimal' and result['minimality_verified']


def test_sequence_engines_use_storage_and_handle_singular_steps(tmp_path):
    import sqlite3
    from jonesrec import MissingDataError, Operator, Q, q
    from pytest import raises

    database = tmp_path/'values.sqlite'
    operators = tmp_path/'operators.sqlite'
    K = Knot('3_1', database=database, operator_db=operators)
    fixture = Path(__file__).parent/'fixtures/trefoil_jones.json.gz'
    with gzip.open(fixture, 'rt') as stream:
        values = dict(json.load(stream))
    with sqlite3.connect(database) as db:
        db.execute('CREATE TABLE honest(knot, n, value, PRIMARY KEY(knot,n))')
        db.execute('CREATE TABLE knot_meta(id, knot, meta)')
        db.executemany('INSERT INTO honest VALUES(?,?,?)',
                       [('3_1', n, values[n]) for n in (1, 2, 3)])
    root = Path(__file__).resolve().parents[1]
    _, binding, _ = receipt(root/'aj/data/stored_A_longitude_3_1_acf512d4a69afd97.json')
    A = Operator.from_record(binding['stored_operator'])
    singular = Operator(Q-q**2) * A
    C = Operator([q**2*Q, 1], operator_class='H')
    with sqlite3.connect(operators) as db:
        db.execute('CREATE TABLE ops(knot, kind, ord, coeffs, valid, terms, id)')
        for i, (kind, op) in enumerate([('A', singular), ('C', C)], 1):
            rows = op._record()[0]['coefficients']
            db.execute('INSERT INTO ops VALUES(?,?,?,?,?,?,?)',
                       ('3_1', kind, op.order(), json.dumps(rows), 1, len(rows), i))

    # Order two at n=4 has first seed n=2, where the added factor vanishes.
    assert K.J()(3) == _stored_laurent(values[3])
    assert K.J()(4) == K.J(engine='closed formula')(4) == _stored_laurent(values[4])
    with raises(ArithmeticError, match='index 4'):
        K.J(engine='operator')(4)
    assert K.C(engine='operator')(4) == K.C(engine='closed formula')(4) == K.C()(4)
    assert K.J(engine='fusion')(3) == _stored_laurent(values[3])
    with raises(MissingDataError, match='No usable'):
        Knot('3_1', database=database, operator_db=tmp_path/'absent.sqlite').C(engine='operator')(1)
