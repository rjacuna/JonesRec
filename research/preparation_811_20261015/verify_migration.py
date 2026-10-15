"""Audit immutable source-transport receipts and copied checkpoint metadata."""
import ast,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store,digest
from matrix_inputs import load
_,provenance=load();directory=ROOT/'out/preparation_811_packed';master=Store(directory/'family.sqlite');records=[];proofs={}
for label,dep in provenance['dependencies'].items():
    side,power=label.split(':');store=Store(directory/f'{side}_{int(power):02d}.sqlite');task=dep['task']
    migration=store.get(task,'equivalent_source_migration',0)
    if migration is None:continue
    proof_hash=migration['proof_sha256'];proof=master.get('decoder-equivalence','proof',proof_hash)
    assert proof is not None and digest(proof)==proof_hash
    changed=[n for n in proof['new_sources'] if proof['old_sources'][n]!=proof['new_sources'][n]]
    assert changed==['packed_polynomial_burden.py'] and proof['random_signed_tests']==16000
    if proof_hash not in proofs:
        texts=[store.get('preparation-sources','python',p['packed_polynomial_burden.py'])['source']
               for p in [proof['old_sources'],proof['new_sources']]]
        def without_digits(text):
            tree=ast.parse(text);tree.body=[n for n in tree.body if not isinstance(n,ast.FunctionDef) or n.name!='digits'];return ast.dump(tree)
        assert without_digits(texts[0])==without_digits(texts[1])
        proofs[proof_hash]=True
    old=migration['old_task'];old_result=store.get(old,'result',0);new_result=store.get(task,'result',0)
    migrated_whole_result=False
    if old_result is not None:
        expected=dict(old_result,task=task,source_sha256=digest(proof['new_sources']))
        assert expected==new_result;migrated_whole_result=True
    common=set(store.slots(old,'packed_commit')) & set(store.slots(task,'packed_commit'))
    assert not store.slots(old,'packed_commit') or common
    for layer in common:assert store.get(old,'packed_commit',layer)==store.get(task,'packed_commit',layer)
    records.append({'diagram':side,'core_power':int(power),'whole_result_transported':migrated_whole_result,
                    'identical_checkpoint_metadata_layers':sorted(map(int,common)),'proof_sha256':proof_hash})
result={'complete':True,'proofs':list(proofs),'records':records,'family':provenance['family']}
with (Path(__file__).resolve().parent/'migration_verification.json').open('x') as out:json.dump(result,out,indent=2)
print('VERIFIED source-compatible migration for',len(records),'slides')
