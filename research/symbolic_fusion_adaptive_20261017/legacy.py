"""Bounded legacy JSON import. No eval, field-expression parser or polynomial GCD.

Legacy fractions were printed from Sage's exact field. The input digest and
original source pin are verified first; only a restricted polynomial grammar
is accepted. Conversion changes representation, not the computed frontier.
"""
import ast,gzip,hashlib,json
from pathlib import Path
from fractions import Fraction
from generic import P,L,F
from sage.rings.fraction_field_element import FractionFieldElement

class JSONStream:
    def __init__(self,handle):self.f=handle;self.buf='';self.dec=json.JSONDecoder()
    def more(self):
        chunk=self.f.read(65536)
        if not chunk:raise EOFError('truncated legacy JSON')
        self.buf+=chunk
    def ws(self):
        while not self.buf.strip():self.more()
        self.buf=self.buf.lstrip()
    def take(self,c):
        self.ws()
        if not self.buf.startswith(c):raise ValueError('expected '+c)
        self.buf=self.buf[len(c):]
    def peek(self):self.ws();return self.buf[0]
    def value(self):
        while True:
            self.ws()
            try:out,n=self.dec.raw_decode(self.buf);self.buf=self.buf[n:];return out
            except json.JSONDecodeError:self.more()

def legacy_rows(path,meta):
    with gzip.open(path,'rt') as f:
        r=JSONStream(f);r.take('{')
        while r.peek()!='}':
            key=r.value();r.take(':')
            if key=='states':
                r.take('[')
                while r.peek()!=']':
                    state,co=r.value();yield tuple(L(*v) for v in state),parse_fraction(co)
                    if r.peek()!=']':r.take(',')
                r.take(']')
            elif key=='weights':
                r.take('[')
                while r.peek()!=']':
                    state,co=r.value();yield (L(*state),),parse_fraction(co)
                    if r.peek()!=']':r.take(',')
                r.take(']');meta['_weights']=True
            else:meta[key]=r.value()
            if r.peek()!='}':r.take(',')
        r.take('}')
        if r.buf.strip() or f.read().strip():raise ValueError('trailing JSON')

def monomial(node):
    if isinstance(node,ast.Constant) and type(node.value)==int:return (0,0,0),Fraction(node.value)
    if isinstance(node,ast.Name) and node.id in ('A','u','v'):
        return tuple(int(node.id==x) for x in ('A','u','v')),Fraction(1)
    if isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):
        e,c=monomial(node.operand);return e,-c if isinstance(node.op,ast.USub) else c
    if isinstance(node,ast.BinOp):
        if isinstance(node.op,ast.Pow):
            e,c=monomial(node.left)
            if not isinstance(node.right,ast.Constant) or type(node.right.value)!=int or node.right.value<0:raise ValueError('invalid power')
            n=node.right.value;return tuple(v*n for v in e),c**n
        if isinstance(node.op,(ast.Mult,ast.Div)):
            e,c=monomial(node.left);f,d=monomial(node.right)
            if isinstance(node.op,ast.Div):
                if any(f):raise ValueError('nonconstant denominator inside polynomial')
                return e,c/d
            return tuple(x+y for x,y in zip(e,f)),c*d
    raise ValueError('not an expanded polynomial monomial')
def polynomial(node):
    terms={};stack=[(node,1)]
    while stack:
        item,sign=stack.pop()
        if isinstance(item,ast.BinOp) and isinstance(item.op,(ast.Add,ast.Sub)):
            stack.append((item.right,sign*(-1 if isinstance(item.op,ast.Sub) else 1)));stack.append((item.left,sign))
        else:
            e,c=monomial(item);terms[e]=terms.get(e,Fraction(0))+sign*c
    from sage.all import QQ
    return P({e:QQ(c.numerator)/QQ(c.denominator) for e,c in terms.items() if c})
def parse_fraction(text):
    node=ast.parse(text.replace('^','**'),mode='eval').body
    if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Div):n,d=polynomial(node.left),polynomial(node.right)
    else:n,d=polynomial(node),P(1)
    if not d:raise ValueError('zero legacy denominator')
    return FractionFieldElement(F,n,d,coerce=False,reduce=False)

def verify_legacy(directory):
    directory=Path(directory);pin=json.loads((directory/'checkpoints/identity.json').read_text())
    for name,digest in pin['source_sha256'].items():
        if hashlib.sha256((directory/name).read_bytes()).hexdigest()!=digest:raise ValueError('legacy source mismatch: '+name)
    if hashlib.sha256((directory/'design.json').read_bytes()).hexdigest()!=pin['design_sha256']:raise ValueError('legacy input mismatch')
    return pin

def import_phase(directory,key,store):
    directory=Path(directory);pin=verify_legacy(directory)
    targets=[Path(p) for p in store.pin.get('inputs',{}) if Path(p).name=='design.json']
    if len(targets)!=1:raise ValueError('legacy import requires one pinned target design')
    target=json.loads(targets[0].read_text());original=json.loads((directory/'design.json').read_text())
    side=key.split('-')[0]
    if target.get('rank')!=original.get('rank') or target.get('designs',{}).get(side)!=original.get('designs',{}).get(side):
        raise ValueError('legacy checkpoint belongs to a different diagram/framing')
    head=json.loads((directory/'checkpoints'/(key+'.head.json')).read_text());path=directory/'checkpoints'/head['file']
    if Path(head['file']).name!=head['file']:raise ValueError('legacy path')
    h=hashlib.sha256()
    with gzip.open(path,'rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
    if h.hexdigest()!=head['sha256']:raise ValueError('legacy checksum')
    meta={'legacy_sha256':head['sha256'],'legacy_source_pin':pin,'legacy_external_dependencies_unpinned':True}
    # Generator updates metadata before the manifest is published.
    rows=legacy_rows(path,meta)
    payload='weights' if key.endswith('-weights') else 'states'
    if key in ('U-left','U-right','V-left','V-right','left-left','left-right','right-left','right-right'):
        side,half=key.split('-');events=json.loads((directory/'design.json').read_text())['designs'][side]['diagram']['instructions']
        cut=next(i for i,e in enumerate(events) if e[0]=='block_loop');total=cut if half=='left' else len(events)-cut-1
        def completed_rows():
            yield from rows
            if meta.get('index')==total:meta['complete']=True
        stream=completed_rows()
    else:stream=rows
    return store.save_rows(key,stream,meta,payload)
