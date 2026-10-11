"""A guard preserves the full generic fusion frontier and resumes exactly."""
from tempfile import TemporaryDirectory
from pathlib import Path
from relative_fusion import evaluate
from le_geometry import peripheral,as_curve
from skein_store import Store,digest

links=[as_curve(peripheral(5,3,0)[0])];expected,stats=evaluate(links,[1])
with TemporaryDirectory() as directory:
    store=Store(Path(directory)/'guard.sqlite');task=digest({'test':'formal-frontier-guard'})
    try:evaluate(links,[1],store=store,task=task,max_states=0)
    except RuntimeError as error:assert 'complete frontier saved' in str(error)
    else:raise AssertionError('guard did not trigger')
    slots=store.slots(task,'frontier');assert slots
    value,resumed=evaluate(links,[1],store=store,task=task)
    assert value==expected and resumed==stats
print('PASS exact full-frontier guard and resumed polynomial equality')
