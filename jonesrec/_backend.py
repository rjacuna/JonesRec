"""Process isolation for legacy engines with script-local imports and globals."""
import json
import os
import operator
from pathlib import Path
import subprocess
import signal
import sys
import tempfile


class BackendError(RuntimeError):
    """An engine failed; no successful certification is inferred."""


class MissingDataError(LookupError):
    """Required independent data or a supported presentation is unavailable."""


def json_data(value):
    """Normalize exact integer scalars, including Sage literals, without rounding.

    Handle mapping keys as well as values: JSON's default encoder callback is
    never called for keys. Unsupported scalars must fail instead of becoming
    approximate numbers or opaque strings.
    """
    if value is None or isinstance(value, (str, bool, int, float)):
        return value
    if isinstance(value, (list, tuple)):
        return [json_data(item) for item in value]
    if isinstance(value, dict):
        result = {}
        for key, item in value.items():
            key = json_data(key)
            if key is not None and not isinstance(key, (str, bool, int, float)):
                raise TypeError('JSON mapping keys must be scalar values.')
            result[key] = json_data(item)
        return result
    try:
        return operator.index(value)
    except TypeError as exc:
        raise TypeError(f'{type(value).__name__} is not JSON data or an exact integer.') from exc


def root():
    path = Path(os.environ.get('JONESREC_ROOT', Path(__file__).resolve().parents[1])).expanduser().resolve()
    if not (path/'minimality/algebra.py').is_file():
        raise BackendError('Set JONESREC_ROOT to the JonesRec checkout containing aj/, minimality/, and twobridge/.')
    return path


def call(operation, payload, *, timeout=None, verbose=False):
    """JSON RPC; never changes notebook cwd, sys.path, argv, or engine globals."""
    checkout = root()
    try:
        import sage.all  # noqa: F401
    except ImportError as exc:
        raise BackendError('Use a SageMath notebook kernel for JonesRec computations.') from exc
    with tempfile.TemporaryDirectory(prefix='jonesrec-api-') as directory:
        request, response = Path(directory)/'request.json', Path(directory)/'response.json'
        request.write_text(json.dumps(json_data({'operation': operation, 'payload': payload})))
        env = dict(os.environ)
        env['PYTHONPATH'] = str(checkout) + os.pathsep + env.get('PYTHONPATH', '')
        child=subprocess.Popen([sys.executable, '-m', 'jonesrec._worker', str(request), str(response)],
            cwd=checkout,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
        try:stdout,stderr=child.communicate(timeout=timeout)
        except (subprocess.TimeoutExpired,KeyboardInterrupt) as exc:
            try: os.killpg(child.pid,signal.SIGTERM)
            except ProcessLookupError: pass
            try:child.communicate(timeout=3)
            except subprocess.TimeoutExpired:
                try: os.killpg(child.pid,signal.SIGKILL)
                except ProcessLookupError: pass
                child.communicate()
            if isinstance(exc,KeyboardInterrupt):raise
            raise BackendError(f'{operation} exceeded the requested timeout; no certificate was issued.') from exc
        if verbose:
            print(stdout, end='')
        if not response.exists():
            raise BackendError(f'{operation} failed (exit {child.returncode}).\n{stderr[-4000:]}')
        result = json.loads(response.read_text())
        if not result['ok']:
            message = result['error']
            if result.get('kind') in ('MissingDataError', 'FileNotFoundError', 'LookupError'):
                raise MissingDataError(message)
            raise BackendError(message + ('\n' + stderr[-4000:] if verbose else ''))
        return result['value']
