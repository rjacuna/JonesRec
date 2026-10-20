"""Byte-bounded Laurent frontier checkpoints with verified latest-only retention.

Fragments may split a single state's polynomial. Only the final manifest
publishes a completed checkpoint after dependency verification. Superseded
generations are then retired; interrupted writes preserve the previous frontier.
Legacy monolithic checkpoints remain readable.
"""
import hashlib
from skein_store import canonical,digest
from checkpoint_retention import checkpoint_writer,publish_checkpoint

SCHEMA = 'laurent-frontier-chunks-v1'
DEFAULT_CHUNK_BYTES = 4*1024*1024


def latest_frontier(store,task):
    """Both storage modes can resume the other's complete checkpoints."""
    candidates=[(int(slot),kind) for kind in ('laurent_frontier','laurent_disk_frontier')
                for slot in store.slots(task,kind)]
    if not candidates:return 0,None
    layer,kind=max(candidates)
    return layer,store.get(task,kind,layer)


@checkpoint_writer
def save_frontier_stream(store,task,layer,peak,state_count,fragments,
                         kind='laurent_disk_frontier',max_chunk_bytes=DEFAULT_CHUNK_BYTES):
    """Write an already ordered fragment stream with bounded index memory.

    Separate manifest bindings avoid conflating two valid serialization orders.
    Pieces retain the established encoding and load_frontier reader.
    """
    if max_chunk_bytes<1024:raise ValueError('invalid frontier chunk limit')
    pending=[];size=2;terms=chunks=0;levels=[]
    fanout=max(2,min(256,(max_chunk_bytes-256)//128))
    def push(link,level=0):
        if level==len(levels):levels.append([])
        levels[level].append(link)
        if len(levels[level])==fanout:
            value={'children':levels[level]};h=digest(value)
            store.put(task,'laurent_frontier_index',h,value)
            levels[level]=[];push({'kind':'index','hash':h},level+1)
    def flush():
        nonlocal pending,size,chunks
        if not pending:return
        payload='['+','.join(pending)+']';h=hashlib.sha256(payload.encode()).hexdigest()
        store.transact([],_encoded=[(task,'laurent_frontier_piece',h,payload)])
        push({'kind':'piece','hash':h});chunks+=1;pending=[];size=2
    def append(key,rows):
        nonlocal size,terms
        record=canonical([key,rows]);length=len(record.encode())
        if length+2>max_chunk_bytes:
            if len(rows)<2:raise ValueError('one frontier term exceeds chunk byte limit')
            mid=len(rows)//2;append(key,rows[:mid]);append(key,rows[mid:]);return
        if size+length+bool(pending)>max_chunk_bytes:flush()
        size+=length+bool(pending);pending.append(record);terms+=len(rows)
    for key,rows in fragments:
        if not rows or any(len(row)!=5 or not row[4] for row in rows):
            raise ValueError('invalid frontier fragment')
        append(key,rows)
    flush()
    # Older blocks live at higher levels; a bounded right fringe finishes the
    # tree without retaining one Python reference per emitted chunk.
    links=[link for level in reversed(levels) for link in level]
    while len(links)>1:
        parents=[]
        for offset in range(0,len(links),fanout):
            value={'children':links[offset:offset+fanout]};h=digest(value)
            store.put(task,'laurent_frontier_index',h,value)
            parents.append({'kind':'index','hash':h})
        links=parents
    manifest={'schema':SCHEMA,'layer':int(layer),'peak':int(peak),
              'states_count':int(state_count),'term_count':terms,
              'root':links[0] if links else None,'chunk_count':chunks,
              'max_chunk_bytes':int(max_chunk_bytes)}
    publish_checkpoint(store,task,kind,layer,manifest)
    return manifest


@checkpoint_writer
def save_frontier(store,task,layer,peak,states,max_chunk_bytes=DEFAULT_CHUNK_BYTES,
                  terms_per_fragment=4096,before_publish=None,transaction_chunks=4,retain=True):
    if max_chunk_bytes < 1024 or terms_per_fragment < 1 or transaction_chunks<1:
        raise ValueError('invalid frontier chunk limits')
    from certification_progress import report
    report('frontier_save_started',task=task,layer=layer,states=len(states))
    chunks=[];pending=[];pending_bytes=2;term_count=0;writes=[]
    def commit():
        if writes:
            store.transact([],_encoded=writes)
            writes.clear()
    def flush():
        nonlocal pending,pending_bytes
        if not pending:return
        payload='['+','.join(pending)+']'
        key=hashlib.sha256(payload.encode()).hexdigest()
        writes.append((task,'laurent_frontier_piece',key,payload))
        if len(writes)>=transaction_chunks:commit()
        chunks.append(key);pending=[];pending_bytes=2
        if len(chunks)%16==0:
            report('frontier_chunks_saved',task=task,layer=layer,chunks=len(chunks))
    def append(key,terms):
        nonlocal pending_bytes
        record=canonical([key,terms]);size=len(record.encode('utf-8'))
        if size+2>max_chunk_bytes:
            if len(terms)<=1:raise ValueError('one frontier term exceeds chunk byte limit')
            middle=len(terms)//2;append(key,terms[:middle]);append(key,terms[middle:]);return
        added=size+(1 if pending else 0)
        if pending_bytes+added>max_chunk_bytes:
            flush();added=size
        pending.append(record);pending_bytes+=added
    # Sorted keys/monomials make partial-write retries deterministic.
    for key in sorted(states):
        poly=states[key]
        if not poly:raise ValueError('empty polynomial in frontier')
        terms=[]
        for monomial,c in sorted(poly.items()):
            if not c:raise ValueError('zero coefficient in frontier')
            terms.append([*monomial,int(c)]);term_count+=1
            if len(terms)==terms_per_fragment:
                append(key,terms);terms=[]
        if terms:append(key,terms)
    flush()
    commit()
    # Keep the completion metadata bounded too: many small pieces must not
    # recreate a giant SQLite row through their list of hashes.
    links=[{'kind':'piece','hash':h} for h in chunks]
    fanout=max(2,min(256,(max_chunk_bytes-256)//128))
    while len(links)>1:
        parents=[]
        for start in range(0,len(links),fanout):
            index={'children':links[start:start+fanout]}
            if len(canonical(index).encode())>max_chunk_bytes:
                raise ValueError('frontier index exceeds chunk byte limit')
            h=digest(index);store.put(task,'laurent_frontier_index',h,index)
            parents.append({'kind':'index','hash':h})
        links=parents
    manifest={'schema':SCHEMA,'layer':int(layer),'peak':int(peak),
              'states_count':len(states),'term_count':term_count,
              'root':links[0] if links else None,'chunk_count':len(chunks),
              'max_chunk_bytes':int(max_chunk_bytes)}
    if len(canonical(manifest).encode())>max_chunk_bytes:
        raise ValueError('frontier manifest exceeds chunk byte limit')
    if before_publish is not None:before_publish(manifest)
    # Publish last. Store.put is transactional, so readers see all or no manifest.
    publish_checkpoint(store,task,'laurent_frontier',layer,manifest,retire=retain)
    report('frontier_save_completed',task=task,layer=layer,chunks=len(chunks),terms=term_count)
    return manifest


def load_frontier(store,task,manifest):
    if 'schema' not in manifest and 'states' in manifest:
        return {tuple(tuple(e) for e in key):{tuple(row[:4]):int(row[4]) for row in poly}
                for key,poly in manifest['states']}
    if manifest.get('schema')!=SCHEMA:raise ValueError('unknown Laurent checkpoint schema')
    result={};terms=0
    loaded_chunks=0
    for chunk in frontier_chunks(store,task,manifest):
        loaded_chunks+=1
        for key,poly in chunk:
            key=tuple(tuple(e) for e in key);target=result.setdefault(key,{})
            for row in poly:
                mon=tuple(row[:4]);c=int(row[4])
                if len(row)!=5 or not c or mon in target:
                    raise ValueError('invalid or duplicate frontier term')
                target[mon]=c;terms+=1
    if loaded_chunks!=manifest.get('chunk_count',loaded_chunks):raise ValueError('frontier chunk count mismatch')
    if len(result)!=manifest['states_count'] or terms!=manifest['term_count']:
        raise ValueError('frontier manifest count mismatch')
    return result


def frontier_chunks(store,task,manifest):
    # Also read early flat chunk manifests; no historical rows are rewritten.
    pending=([{'kind':'piece','hash':h} for h in reversed(manifest['chunks'])]
             if 'chunks' in manifest else ([manifest['root']] if manifest['root'] else []))
    while pending:
        link=pending.pop();kind=link['kind'];expected=link['hash']
        if kind not in ('piece','index'):raise ValueError('unknown frontier link type')
        value=store.get(task,'laurent_frontier_'+kind,expected)
        if value is None or digest(value)!=expected:raise ValueError('missing or corrupt frontier chunk/index')
        if kind=='piece':yield value
        else:pending.extend(reversed(value['children']))
