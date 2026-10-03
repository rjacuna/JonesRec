"""Regression checks for birth-safe cleanup when macOS rejects group signals."""
import signal
import unittest
from unittest.mock import Mock, call, patch

import memory_guard


class TerminateFamilyTests(unittest.TestCase):
    def run_cleanup(self, group_error, live=True):
        identity = {'pid': 123, 'start': 456}
        meter = Mock()
        meter.usage.return_value = identity if live else None
        with patch.object(memory_guard, 'processes', return_value={123: (1, 123)}), \
             patch.object(memory_guard.time, 'sleep'), \
             patch.object(memory_guard.os, 'killpg', side_effect=group_error) as groups, \
             patch.object(memory_guard.os, 'kill') as pids:
            memory_guard.terminate_family(meter, 123, {123: identity})
        return groups, pids

    def test_denied_group_signals_still_kill_tracked_pid(self):
        groups, pids = self.run_cleanup(PermissionError('denied'))
        self.assertEqual(groups.call_args_list,
                         [call(123, signal.SIGTERM), call(123, signal.SIGKILL)])
        self.assertEqual(pids.call_args_list,
                         [call(123, signal.SIGTERM), call(123, signal.SIGKILL)])

    def test_vanished_group_still_checks_individual_pid(self):
        _, pids = self.run_cleanup(ProcessLookupError('gone'))
        self.assertEqual(pids.call_args_list,
                         [call(123, signal.SIGTERM), call(123, signal.SIGKILL)])

    def test_gone_pid_is_never_signalled(self):
        groups, pids = self.run_cleanup(PermissionError('denied'), live=False)
        groups.assert_not_called()
        pids.assert_not_called()

    def test_reused_pid_is_never_signalled(self):
        identity = {'pid': 123, 'start': 456}
        meter = Mock()
        meter.usage.return_value = {'pid': 123, 'start': 999}
        with patch.object(memory_guard, 'processes', return_value={123: (1, 123)}), \
             patch.object(memory_guard.time, 'sleep'), \
             patch.object(memory_guard.os, 'killpg') as groups, \
             patch.object(memory_guard.os, 'kill') as pids:
            memory_guard.terminate_family(meter, 123, {123: identity})
        groups.assert_not_called()
        pids.assert_not_called()

    def test_individual_permission_error_is_not_hidden(self):
        identity = {'pid': 123, 'start': 456}
        meter = Mock()
        meter.usage.return_value = identity
        with patch.object(memory_guard, 'processes', return_value={123: (1, 123)}), \
             patch.object(memory_guard.time, 'sleep'), \
             patch.object(memory_guard.os, 'killpg', side_effect=PermissionError('group denied')), \
             patch.object(memory_guard.os, 'kill', side_effect=PermissionError('PID denied')):
            with self.assertRaisesRegex(PermissionError, 'PID denied'):
                memory_guard.terminate_family(meter, 123, {123: identity})


if __name__ == '__main__':
    unittest.main()
