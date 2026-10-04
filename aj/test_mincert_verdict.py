"""Adversarial verdict/CLI regressions; mocked arithmetic is not a math check.

Load only the reporting functions by AST so these small tests need no Sage job
or stored knot data. The actual arithmetic checker is unchanged by this repair.
"""
import argparse
import ast
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch


def reporting_namespace():
    source = Path(__file__).with_name('mincert_check.py')
    names = {'CheckFail', 'need', 'is_int', 'check_certificate', 'verdict_text', 'main'}
    tree = ast.parse(source.read_text())
    selected = ast.Module(body=[node for node in tree.body if
                               isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in names],
                          type_ignores=[])
    ns = {'time': time, 'json': json, 'argparse': argparse, 'sys': sys,
          'os': type('MockOS', (), {'chdir': staticmethod(lambda _: None)}),
          'ROOT': str(source.parent.parent), '__doc__': 'mocked verdict regression',
          'selftest_compound': lambda: None}
    exec(compile(selected, str(source), 'exec'), ns)
    ns['load_inputs'] = lambda _: (None, None, None)
    ns['check_common'] = lambda *args: ({'admissible': [0, 1, 2]}, ['mock common checks'])

    def check_order(m, record, info):
        ns['need'](record == 'mock exclusion', 'missing or failed order %d' % m)
        return 'mock order exclusion'

    ns['check_order'] = check_order
    return ns


def certificate():
    return {'format': 'mincert/1', 'kind': 'A', 'knot': 'mock', 'g': 2,
            'orders': {str(m): 'mock exclusion' for m in (0, 1, 2)},
            'open_orders': [], 'status': 'MINIMAL (legacy claim)'}


class VerdictTests(unittest.TestCase):
    def setUp(self):
        self.ns = reporting_namespace()

    def check(self, cert=None, orders=None):
        return self.ns['check_certificate'](cert or certificate(), verbose=False, orders_only=orders)

    def test_single_passing_order_is_partial_even_with_minimal_claim(self):
        res = self.check(orders=[1])
        self.assertTrue(res['checked_orders_ok'])
        self.assertFalse(res['ok'])
        self.assertFalse(res['coverage_complete'])
        self.assertEqual(res['unchecked_orders'], [0, 2])
        self.assertNotIn('MINIMAL', self.ns['verdict_text'](res))

    def test_empty_unknown_duplicate_and_noninteger_selections_fail(self):
        for orders in ([], [99], [1, 99], [1, 1], [True], ['1']):
            with self.subTest(orders=orders):
                res = self.check(orders=orders)
                self.assertFalse(res['ok'])
                self.assertFalse(res['checked_orders_ok'])
                self.assertEqual(res['orders'], {})

    def test_complete_order_check_is_explicitly_conditional(self):
        for orders in (None, [2, 0, 1]):
            with self.subTest(orders=orders):
                res = self.check(orders=orders)
                self.assertTrue(res['ok'])
                self.assertTrue(res['coverage_complete'])
                self.assertFalse(res['annihilation_verified'])
                self.assertIn('conditional on all-index annihilation', self.ns['verdict_text'](res))
                self.assertIn('actual sequence-value bindings', res['conditional_on'])

    def test_missing_or_corrupted_order_cannot_be_hidden_by_status(self):
        for record in (None, 'bad exclusion'):
            cert = certificate()
            cert['orders']['2'] = record
            res = self.check(cert)
            self.assertFalse(res['ok'])
            self.assertFalse(res['checked_orders_ok'])
            self.assertTrue(res['coverage_complete'])
            self.assertEqual(self.ns['verdict_text'](res), 'NOT CONFIRMED')

    def test_failed_common_check_cannot_be_overridden_by_orders(self):
        self.ns['check_common'] = lambda *args: self.ns['need'](False, 'bad binding')
        res = self.check(orders=[1])
        self.assertFalse(res['ok'])
        self.assertFalse(res['checked_orders_ok'])

    def run_cli(self, orders):
        with tempfile.TemporaryDirectory() as directory:
            cert_path = Path(directory) / 'input.json'
            report_path = Path(directory) / 'verdict.json'
            cert_path.write_text(json.dumps(certificate()))
            argv = ['mincert_check.py', str(cert_path), '--json', str(report_path)]
            if orders is not None:
                argv += ['--orders', orders]
            output = io.StringIO()
            with patch.object(sys, 'argv', argv), contextlib.redirect_stdout(output), \
                    contextlib.redirect_stderr(output), self.assertRaises(SystemExit) as stopped:
                self.ns['main']()
            report = json.loads(report_path.read_text()) if report_path.exists() else None
            return stopped.exception.code, output.getvalue(), report

    def test_cli_partial_success_has_zero_exit_but_no_full_verdict(self):
        code, text, report = self.run_cli('1')
        self.assertEqual(code, 0)
        self.assertIn('PARTIAL', text)
        self.assertNotIn('MINIMAL', text)
        self.assertFalse(report[0]['ok'])
        self.assertTrue(report[0]['checked_orders_ok'])
        self.assertFalse(report[0]['annihilation_verified'])

    def test_cli_unknown_and_empty_orders_rejected(self):
        for orders in ('99', ''):
            with self.subTest(orders=orders):
                code, text, _ = self.run_cli(orders)
                self.assertNotEqual(code, 0)
                self.assertNotIn('MINIMAL', text)

    def test_cli_full_success_exposes_assumption_in_text_and_json(self):
        code, text, report = self.run_cli(None)
        self.assertEqual(code, 0)
        self.assertIn('conditional on all-index annihilation', text)
        self.assertTrue(report[0]['ok'])
        self.assertFalse(report[0]['annihilation_verified'])


if __name__ == '__main__':
    unittest.main()
