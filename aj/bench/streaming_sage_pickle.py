"""Sage-compatible zlib pickle IO without whole-pickle memory buffers."""
import tempfile
import zlib
from sage.misc import persist


class _CompressedWriter:
    def __init__(self,stream):
        self.stream=stream
        self.compressor=zlib.compressobj()

    def write(self,data):
        for start in range(0,len(data),65536):
            self.stream.write(self.compressor.compress(memoryview(data)[start:start+65536]))
        return len(data)

    def finish(self):self.stream.write(self.compressor.flush())


def save(payload,path):
    with open(path,'xb') as stream:
        writer=_CompressedWriter(stream)
        try:
            persist.SagePickler(writer,py2compat=False).dump(payload)
            writer.finish()
        finally:
            persist.already_pickled={}


def load(path):
    # Disk spooling lets SageUnpickler read frames directly, without keeping
    # compressed bytes and the whole expanded pickle alongside both objects.
    with tempfile.TemporaryFile() as expanded,open(path,'rb') as compressed:
        decoder=zlib.decompressobj()
        while chunk:=compressed.read(65536):
            while chunk:
                expanded.write(decoder.decompress(chunk,65536))
                chunk=decoder.unconsumed_tail
        expanded.write(decoder.flush())
        if not decoder.eof or decoder.unused_data:
            raise ArithmeticError('incomplete or trailing compressed Sage pickle')
        expanded.seek(0)
        return persist.SageUnpickler(expanded).load()
