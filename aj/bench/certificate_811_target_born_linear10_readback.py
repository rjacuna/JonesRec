"""Independent exact readback of the kernel-bound born22 linear row10.

No Sage or Lean evaluation is used here. Literal arithmetic is parsed to
rational polynomials, then compared by cross multiplication to the portable
coefficient bank. The Lean theorem supplies actual finite-source semantics.
"""
import ast,hashlib,json,re
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import ONE,plus,times,scale
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    bankpath=OUT/'actual_raw9_born22_portable_coefficient_leaves.json'
    bank=json.loads(bankpath.read_text());record=bank['records'][10]
    path=ROOT/'lean/JonesRec/Holonomic/TargetClosureBornLinear10_811.lean';text=path.read_text()
    variables={name:{tuple(int(i==j) for i in range(4)):Fraction(1)} for j,name in enumerate(['v','N','Y','Z'])}
    def walk(n):
        if isinstance(n,ast.Constant) and type(n.value) is int:return scale(ONE,n.value),ONE
        if isinstance(n,ast.Name) and n.id in variables:return variables[n.id],ONE
        if isinstance(n,ast.UnaryOp) and isinstance(n.op,ast.USub):
            a,b=walk(n.operand);return scale(a,-1),b
        if isinstance(n,ast.BinOp):
            a,b=walk(n.left)
            if isinstance(n.op,ast.Pow) and isinstance(n.right,ast.Constant) and type(n.right.value) is int and n.right.value>=0:
                num=den=ONE
                for _ in range(n.right.value):num,den=times(num,a),times(den,b)
                return num,den
            c,d=walk(n.right)
            if isinstance(n.op,ast.Add):return plus(times(a,d),times(c,b)),times(b,d)
            if isinstance(n.op,ast.Sub):return plus(times(a,d),scale(times(c,b),-1)),times(b,d)
            if isinstance(n.op,ast.Mult):return times(a,c),times(b,d)
            if isinstance(n.op,ast.Div):return times(a,d),times(b,c)
        raise ValueError('Unsupported literal fraction syntax')
    def parse(s):return walk(ast.parse(re.sub(r':\s*K','',s).replace('^','**'),mode='eval').body)
    def portable(d):return tuple({tuple(e)+(0,):Fraction(c) for e,c in d[key]} for key in ['numerator','denominator'])
    expected_supports={'coefficient55':[10,43,54],'primitive11':[10],'lower11':[10],'upper11':[10]}
    for role,expected in expected_supports.items():
        support=[i for i,x in enumerate(record[role]) if x['numerator']]
        if support!=expected:raise ArithmeticError('Portable bank support differs: '+role)
    compact=lambda s:re.sub(r'\s+','',s)
    schema={
        'coefficients': 'if i=10 then c10 v N else if i=43 then c43 v N else if i=54 then c54 v N else 0',
        'primitive': 'Pi.single 10 (Y-v^2*N^2)',
        'upperRow': 'Pi.single 10 (upper v N)'}
    for name,expected in schema.items():
        body=re.search(r'^def '+name+r' .*? :=\s*(.*?)(?=\n(?:def|private theorem|theorem))',text,re.M|re.S)[1]
        if compact(body)!=compact(expected):raise ArithmeticError('Lean sparse vector schema differs: '+name)
    checked=[]
    for name,desired in [('c10',record['coefficient55'][10]),('c43',record['coefficient55'][43]),('c54',record['coefficient55'][54]),('upper',record['upper11'][10])]:
        literal=re.search(r'^def '+name+r' \(v N : K\) : K := (.*)$',text,re.M)[1]
        a,b=parse(literal);c,d=portable(desired)
        if times(a,d)!=times(c,b):raise ArithmeticError('Lean coefficient differs from pinned bank: '+name)
        if times(plus(a,b),d)==times(c,b):raise ArithmeticError('unit mutation escaped readback: '+name)
        checked.append(name)
    for name,literal,desired in [('primitive','Y-v^2*N^2',record['primitive11'][10]),
                                  ('lower','1-v^2*N^2',record['lower11'][10])]:
        a,b=parse(literal);c,d=portable(desired)
        if times(a,d)!=times(c,b):raise ArithmeticError('Primitive/face coefficient differs: '+name)
        if times(plus(a,b),d)==times(c,b):raise ArithmeticError('Primitive/face mutation escaped: '+name)
        checked.append(name)
    report=dict(status='kernel_bound_born_linear10_literal_readback',portable_bank_sha256=hashlib.sha256(bankpath.read_bytes()).hexdigest(),
        lean_source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),rational_coefficient_bindings=checked,
        mutations_rejected=len(checked),vector_supports=expected_supports,sparse_schemas_checked=list(schema),actual_semantics_theorem='JonesRec.Holonomic.TargetClosureBornLinear10_811.actual_serialized_row',
        remaining_born_rows=21)
    (OUT/'actual_raw9_born_linear10_lean_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))


if __name__=='__main__':main()
