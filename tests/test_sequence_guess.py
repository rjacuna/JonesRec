"""Run with sage -python -m unittest discover -s tests -p test_sequence_guess.py."""
import json
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from jonesrec import Knot, E, Q, q
from jonesrec.api import Sequence
from jonesrec._backend import MissingDataError, root


class SequenceGuess(unittest.TestCase):
    def test_values_are_transported_from_the_actual_start_index(self):
        f = Sequence('f', lambda n: q**(n*(n-1)//2), start=5)
        L = f.guess(method='values', terms=16, max_order=1, max_degree=1,
                    primes=2, max_points=256, timeout=60)
        self.assertEqual(L.op(), (E-Q) if L[1] == 1 else (Q-E))
        self.assertEqual([L(f,n) for n in range(5,10)], [0]*5)
        self.assertEqual(L.metadata['sequence_start'], 5)
        self.assertEqual(L.metadata['status'], 'guessed')

    def test_knot_guess_delegates_to_the_selected_sequence(self):
        K = Knot.from_data('example', jones=lambda n: q**(n-1))
        sentinel = object()
        with patch.object(Sequence, 'guess', autospec=True, return_value=sentinel) as guess:
            self.assertIs(K.guess('A', terms=24), sentinel)
            self.assertIs(guess.call_args.args[0], K.J())
            self.assertEqual(guess.call_args.kwargs, {'terms':24})
            self.assertIs(K.guess('C', max_order=2), sentinel)
            self.assertIs(guess.call_args.args[0], K.C())

    def test_invalid_requests_do_not_start_a_backend(self):
        f = Sequence('f', lambda n: q**n)
        with patch('jonesrec._backend.call') as backend:
            for options in ({'method':'bad'}, {'terms':1}, {'max_order':1.5},
                            {'primes':1}, {'max_terms':2},
                            {'method':'values','max_terms':32}):
                with self.assertRaises(ValueError): f.guess(**options)
            with self.assertRaises(MissingDataError): f.guess(method='modular')
            backend.assert_not_called()

    def test_no_candidate_is_reported_as_missing_data(self):
        f = Sequence('f', lambda n: q**n)
        with patch('jonesrec._backend.call', return_value={'record':None,'info':{}}):
            with self.assertRaises(MissingDataError): f.guess(terms=4)

    def test_modular_guesses_use_the_selected_databases_and_no_exact_callback(self):
        # A tiny independent database supplies the geometric source and honest
        # values. Native guessing must write kernels/operators here, not to the
        # project databases. Both reconstructions execute the real solver.
        with tempfile.TemporaryDirectory() as directory:
            database = Path(directory)/'values.sqlite'
            operators = Path(directory)/'operators.sqlite'
            with sqlite3.connect(root()/'out/jonesrec.sqlite') as source, sqlite3.connect(database) as dest:
                for table in ('honest','knot_meta'):
                    schema=source.execute('SELECT sql FROM sqlite_master WHERE name=?',(table,)).fetchone()[0]
                    dest.execute(schema)
                    rows=source.execute('SELECT * FROM '+table+' WHERE knot=?',('4_1',)).fetchall()
                    dest.executemany('INSERT INTO '+table+' VALUES ('+','.join('?' for _ in rows[0])+')',rows)
            K = Knot('4_1', database=database, operator_db=operators)
            J, C = K.J(), K.C()
            with patch.object(J,'_evaluator',side_effect=AssertionError('exact Jones callback')), \
                 patch.object(C,'_evaluator',side_effect=AssertionError('exact Habiro callback')):
                A = J.guess(terms=64, max_terms=64, timeout=120)
                H = C.guess(terms=24, max_terms=24, timeout=120)
            self.assertEqual((A.order(),H.order()), (3,1))
            self.assertEqual(A.metadata['method'], 'modular')
            self.assertEqual(H.metadata['method'], 'modular')
            self.assertGreater(A.metadata['search']['exact_windows'], 0)
            with sqlite3.connect(operators) as db:
                self.assertEqual(db.execute('SELECT kind,source FROM ops ORDER BY id').fetchall(),
                                 [('A','notebook modular guess'),('C','notebook modular guess')])
            for L, f in ((A,J),(H,C)):
                self.assertEqual([L(f,n) for n in range(f.start,f.start+4)], [0]*4)


if __name__ == '__main__': unittest.main()
