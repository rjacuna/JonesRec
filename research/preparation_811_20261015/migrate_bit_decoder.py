"""Transport immutable work across the proved power-of-two decoder rewrite."""
import ast,hashlib,json,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'twobridge'))
import prepare_shared as P
import prepare_packed as R
from skein_store import Store,digest


def main():
    directory=ROOT/'out/preparation_811_packed';master=Store(directory/'family.sqlite');new_sources=P.source_identity()
    with master.connect() as db:
        families=[(t,json.loads(s)) for t,s in db.execute("SELECT b.task,o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.kind='family'")]
    candidates=[(t,d) for t,d in families if d['sources'].keys()==new_sources.keys()
                and [n for n in new_sources if new_sources[n]!=d['sources'][n]]==['packed_polynomial_burden.py']]
    if len(candidates)!=1:raise ValueError('select one family differing only in the decoder')
    old_family,definition=candidates[0]
    old_sources=definition['sources'];changed=[n for n in new_sources if new_sources[n]!=old_sources[n]]
    assert changed==['packed_polynomial_burden.py'],changed
    sample=Store(directory/'left_00.sqlite')
    old_text=sample.get('preparation-sources','python',old_sources[changed[0]])['source']
    new_text=(ROOT/'twobridge'/changed[0]).read_text()
    def without_decoder(text):
        tree=ast.parse(text);tree.body=[n for n in tree.body if not isinstance(n,ast.FunctionDef) or n.name!='digits']
        return ast.dump(tree)
    assert without_decoder(old_text)==without_decoder(new_text)
    old_ns={};new_ns={};exec(old_text,old_ns);exec(new_text,new_ns)
    import random
    rng=random.Random(811);checks=0
    for bits in [2,4,8,16,32,64,128,256]:
        for _ in range(2000):
            n=rng.randrange(1,40);half=1<<(bits-1)
            p=sum(rng.randrange(-half+1,half)<<(i*bits) for i in range(n))
            assert list(old_ns['digits'](-30,p,bits))==list(new_ns['digits'](-30,p,bits));checks+=1
    proof={'schema':'exact-power-of-two-decoder-equivalence-v1','old_sources':old_sources,'new_sources':new_sources,
           'changed_file':changed[0],'unchanged_AST_except_digits':True,'random_signed_tests':checks,
           'integer_identities':['z % 2^k = z & (2^k-1)','z // 2^k = z >> k'],
           'quantifiers':'all Python integers z and positive integer k; both loop states agree inductively'}
    proof_hash=digest(proof);master.put('decoder-equivalence','proof',proof_hash,proof)
    for name,sha in new_sources.items():master.put('preparation-sources','python',sha,{'source':(ROOT/'twobridge'/name).read_text()})
    new_definition=dict(definition,sources=new_sources)
    new_family='8_11-packed-slides-'+digest({'inputs':definition['inputs'],'sources':new_sources})
    master.put(new_family,'family',0,new_definition)
    copied=[]
    for row in definition['inputs']:
        name=row['diagram'];power=row['core_power'];store=Store(directory/f'{name}_{power:02d}.sqlite')
        spec=row['selected_spec'];old_task=R.SCHEMA+'-'+digest({'spec':spec,'sources':old_sources});new_task=R.SCHEMA+'-'+digest({'spec':spec,'sources':new_sources})
        P.B.replay_moves(row['source_spec'],row['selected_moves'],spec)
        store.put(new_task,'input',0,{'schema':R.SCHEMA,'spec':spec,'sources':new_sources,'kernel':'packed-polynomial-sharing'})
        store.put('preparation-sources','python',new_sources[changed[0]],{'source':new_text})
        store.put(new_task,'equivalent_source_migration',0,{'old_task':old_task,'proof_sha256':proof_hash})
        store.put('decoder-equivalence','proof',proof_hash,proof)
        commits=sorted(map(int,store.slots(old_task,'packed_commit')))
        prefixes=sorted(map(int,store.slots(old_task,'prefix_reuse')))
        layers=set(commits[-1:])
        if power in [18,25]:layers.update(commits[-2:])
        if prefixes:layers.add(prefixes[-1])
        for layer in sorted(layers):
            meta=store.get(old_task,'packed_commit',layer)
            if meta is None:continue
            # The proven decoder identity leaves every packed byte unchanged.
            # Rebind existing immutable chunks without expanding coefficients.
            for sha in meta['chunks']:
                with store.connect() as db:
                    payload=db.execute('SELECT o.payload FROM skein_bindings b JOIN skein_objects o ON o.hash=b.object_hash WHERE b.task=? AND b.kind=? AND b.slot=?',
                                       (old_task,'packed_piece',sha)).fetchone()[0]
                assert hashlib.sha256(payload.encode()).hexdigest()==sha
                store.transact([],_encoded=[(new_task,'packed_piece',sha,payload)])
            store.put(new_task,'packed_commit',layer,meta)
            if layer in prefixes:store.put(new_task,'prefix_reuse',layer,store.get(old_task,'prefix_reuse',layer))
        result=store.get(old_task,'result',0)
        if result is not None:
            if row.get('known_polynomial') is not None:assert result['polynomial']==row['known_polynomial']
            result=dict(result,task=new_task,source_sha256=digest(new_sources));store.put(new_task,'result',0,result)
            master.put(new_task,'result',0,result)
            old_binding=master.get(old_family,'slide',f'{name}:{power}')
            old_binding=old_binding or {'diagram':name,'core_power':power,'marked_move_replay':True,
                'prior_output_matched':row.get('known_polynomial') is not None,'checkpoint_store':str(store.path)}
            binding=dict(old_binding,task=new_task,result_sha256=digest(result),equivalent_source_migration=proof_hash)
            master.put(new_family,'slide',f'{name}:{power}',binding)
        copied.append({'diagram':name,'core_power':power,'completed':result is not None,'checkpoint_layers':sorted(layers)})
        print(json.dumps(copied[-1]),flush=True)
    summary={'old_family':old_family,'new_family':new_family,'proof_sha256':proof_hash,'copied':copied}
    target=Path(__file__).resolve().parent/'decoder_migration.json'
    if target.exists():
        if json.loads(target.read_text())!=summary:raise ValueError('migration export conflict')
    else:
        with target.open('x') as out:json.dump(summary,out,indent=2)
    print('MIGRATED',new_family,flush=True)

if __name__=='__main__':main()
