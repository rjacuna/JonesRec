"""Run SkeinA's actual pure plat/word code without its FLINT dependencies."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

source_root = Path('/Users/drakezhard/Projects/SkeinA/src')
plat = (source_root/'Tangle/Plat.hs').read_text()
word = (source_root/'Tangle/Word.hs').read_text()
import_line = 'import Tangle.State (Letter(..))'
assert plat.count(import_line) == 1
assert plat.count('artin ::') == 1
# The imported type is exactly Letter from State.hs; no algorithms are edited.
definition = 'data Letter = Letter { lPos :: Int, lSign :: Int } deriving (Eq, Show)\n\n'
pure = plat.replace(import_line, '').replace('artin ::', definition+'artin ::')
with tempfile.TemporaryDirectory(prefix='categorical-skeina-') as temporary:
    folder = Path(temporary)
    (folder/'Tangle').mkdir()
    (folder/'Tangle/Plat.hs').write_text(pure)
    (folder/'Tangle/Word.hs').write_text(word)
    (folder/'Main.hs').write_text(
        'import Tangle.Plat\nimport Tangle.Word (letters)\n'
        'main = print (letters (longitude (platOfBridge 3 1)))\n')
    completed = subprocess.run([
        '/Users/drakezhard/.ghcup/bin/runghc', '-i', '-i'+temporary,
        str(folder/'Main.hs')], capture_output=True, text=True, check=True)
    actual = json.loads(completed.stdout.strip())
receipt = json.loads(Path(__file__).with_name('categorical_gate.json').read_text())
renamed = [(1 if a > 0 else -1)*(2 if abs(a) == 3 else abs(a)) for a in actual]
assert renamed == receipt['longitude_word'], (actual, receipt['longitude_word'])
result = {'actual_skeina_word_matches_python_transcription': True,
          'skeina_word': actual, 'matrix_word': renamed,
          'conversion': 'SkeinA top generators 1,3 become local ribbon generators 1,2',
          'plat_sha256': hashlib.sha256(plat.encode()).hexdigest(),
          'word_sha256': hashlib.sha256(word.encode()).hexdigest(),
          'adapter': 'inline the identical Letter type; no algorithm edits; original Plat.hs and Word.hs otherwise retained'}
path = Path(__file__).with_name('skeina_word_check.json')
if path.exists():
    raise FileExistsError(path)
path.write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps(result))
