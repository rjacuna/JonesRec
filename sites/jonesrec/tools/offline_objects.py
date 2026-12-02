"""JonesRec shard transport. A count and count+1 absolute little-endian uint32
offsets precede the individually gzip-compressed coefficient runs.
"""
import base64
from itertools import accumulate
import json
from pathlib import Path
import struct


def pack_records(records):
    count = len(records)
    offsets = accumulate(map(len, records), initial=4*(count+2))
    header = struct.pack(f'<{count+2}I', count, *offsets)
    return b''.join([header, *records])


def offline_script(path):
    """Render the exact classic script consumed by file:// and script archives."""
    path = Path(path)
    blob = path.read_bytes()
    (count,) = struct.unpack_from('<I', blob)
    header_end = 4*(count+2)
    if header_end > len(blob):
        raise ValueError(f'Truncated shard {path}')
    offsets = struct.unpack_from(f'<{count+1}I', blob, 4)
    if offsets[0] != header_end or offsets[-1] != len(blob) or any(a >= b for a,b in zip(offsets, offsets[1:])):
        raise ValueError(f'Invalid shard offsets in {path}')
    parts = [base64.b64encode(blob[a:b]).decode('ascii') for a,b in zip(offsets, offsets[1:])]
    key = path.parent.name + '/' + path.stem
    return ('JRObjectAsset('+json.dumps(key)+','+json.dumps(parts,separators=(',',':'))+');\n').encode('ascii')
