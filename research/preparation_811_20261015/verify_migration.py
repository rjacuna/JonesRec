"""Audit every immutable source-transport hop and copied checkpoint."""
import ast,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
from skein_store import Store,digest
from matrix_inputs import load
from checkpoint_archives import read_store
_,provenance=load();directory=ROOT/'out/preparation_811_packed';master=Store(directory/'family.sqlite');records=[];proofs={}
with read_store(directory/'left_00.sqlite') as archive:
    for label,dep in provenance['dependencies'].items():
        side,power=label.split(':');task=dep['task'];seen=set();hops=[]
        with read_store(directory/f'{side}_{int(power):02d}.sqlite') as store:
            while True:
                if task in seen:raise ValueError('migration cycle')
                seen.add(task);migration=store.get(task,'equivalent_source_migration',0)
                if migration is None:break
                proof_hash=migration['proof_sha256'];proof=master.get('decoder-equivalence','proof',proof_hash)
                assert proof is not None and digest(proof)==proof_hash
                changed=[n for n in proof['new_sources'] if proof['old_sources'][n]!=proof['new_sources'][n]]
                assert changed==['packed_polynomial_burden.py'] and proof['random_signed_tests']==16000
                if proof_hash not in proofs:
                    texts=[]
                    for manifest in [proof['old_sources'],proof['new_sources']]:
                        obj=store.get('preparation-sources','python',manifest['packed_polynomial_burden.py'])
                        if obj is None:obj=archive.get('preparation-sources','python',manifest['packed_polynomial_burden.py'])
                        texts.append(obj['source'])
                    def without_digits(text):
                        tree=ast.parse(text);tree.body=[n for n in tree.body if not isinstance(n,ast.FunctionDef) or n.name!='digits'];return ast.dump(tree)
                    assert without_digits(texts[0])==without_digits(texts[1])
                    proofs[proof_hash]=proof['schema']
                old=migration['old_task'];old_result=store.get(old,'result',0);new_result=store.get(task,'result',0)
                transported=False
                if old_result is not None:
                    expected=dict(old_result,task=task,source_sha256=digest(proof['new_sources']))
                    assert expected==new_result;transported=True
                common=set(store.slots(old,'packed_commit')) & set(store.slots(task,'packed_commit'))
                assert not store.slots(old,'packed_commit') or common
                for layer in common:assert store.get(old,'packed_commit',layer)==store.get(task,'packed_commit',layer)
                hops.append({'task':task,'whole_result_transported':transported,
                             'identical_checkpoint_metadata_layers':sorted(map(int,common)),'proof_sha256':proof_hash})
                task=old
        records.append({'diagram':side,'core_power':int(power),'hops':hops})
result={'complete':True,'proofs':proofs,'records':records,'family':provenance['family']}
target=Path(__file__).resolve().parent/'migration_verification.json'
if target.exists():
    if json.loads(target.read_text())!=result:raise ValueError('verification artifact conflict')
else:
    with target.open('x') as out:json.dump(result,out,indent=2)
print('VERIFIED source-compatible migration chains for',len(records),'slides')
