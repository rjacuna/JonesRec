"""Bind both six-channel Lean born relations to all twelve original bank rows."""
import ast,hashlib,json,re
from fractions import Fraction
from pathlib import Path
from certificate_811_physical_second_local_readback import ONE,plus,times,scale
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'


def main():
    bankpath=OUT/'actual_raw9_born22_portable_coefficient_leaves.json';bank=json.loads(bankpath.read_text())
    paths={key:ROOT/('lean/JonesRec/Holonomic/'+name+'.lean') for key,name in [
        ('linear','TargetClosureBornDiagonalLinear811'),('zero','TargetClosureBornDiagonalZero811'),
        ('linear_scalar','TargetClosureBornLinear10_811'),('zero_scalar','TargetClosureBornZeroScalar811')]}
    texts={key:p.read_text() for key,p in paths.items()};variables={name:{tuple(int(i==j) for i in range(4)):Fraction(1)} for j,name in enumerate(['v','N','Y','Z'])}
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
        raise ValueError('Unsupported arithmetic syntax')
    def parse(s):return walk(ast.parse(re.sub(r':\s*K','',s).replace('^','**'),mode='eval').body)
    def portable(d):return tuple({tuple(e)+(0,):Fraction(c) for e,c in d[key]} for key in ['numerator','denominator'])
    def same(a,b):return times(a[0],b[1])==times(b[0],a[1])
    compact=lambda s:re.sub(r'\s+','',s)
    scalar={};checked=[];mutations=0
    for kind,names,primitive in [('linear',['c10','c43','c54'],'Y-v^2*N^2'),('zero',['c0','c3','c4'],'1/Y-1/(v^2*N^2)')]:
        text=texts[kind+'_scalar'];proto=bank['records'][10 if kind=='linear' else 21]
        scalar[kind]=[]
        for name,index in zip(names,[10,43,54]):
            literal=re.search(r'^def '+name+r' \(v N : K\) : K := (.*)$',text,re.M)[1]
            pair=parse(literal)
            if not same(pair,portable(proto['coefficient55'][index])):raise ArithmeticError('Scalar coefficient differs: '+kind+name)
            scalar[kind].append(pair)
        scalar[kind].extend([parse(re.search(r'^def upper \(v N : K\) : K := (.*)$',text,re.M)[1]),parse(primitive),parse(primitive.replace('Y','1'))])
        generic=texts[kind]
        schemas={'channel':'![2,3,7,8,9,10]',
          'coefficientRow':'Pi.single (finProdFinEquiv ((0 : Fin 5),channel r)) ('+names[0]+' v N) + Pi.single (finProdFinEquiv ((3 : Fin 5),channel r)) ('+names[1]+' v N) + Pi.single (finProdFinEquiv ((4 : Fin 5),channel r)) ('+names[2]+' v N)',
          'primitiveRow':'Pi.single (channel r) ('+('Y-v^2*N^2' if kind=='linear' else 'primitive v N Y')+')',
          'terminalRow':'Pi.single (channel r) (upper v N)'}
        for name,expected in schemas.items():
            body=re.search(r'^def '+name+r' .*? :=\s*(.*?)(?=\n(?:def|theorem))',generic,re.M|re.S)[1]
            if compact(body)!=compact(expected):raise ArithmeticError('Vector schema differs: '+kind+name)
        if kind=='zero':
            body=re.search(r'^def primitive \(v N Y : K\) : K := (.*)$',text,re.M)[1]
            if not same(parse(body),parse(primitive)):raise ArithmeticError('Zero primitive definition differs')
        for channel in [2,3,7,8,9,10]:
            index=channel+(0 if kind=='linear' else 11);record=bank['records'][index]
            expected={'coefficient55':{channel:scalar[kind][0],33+channel:scalar[kind][1],44+channel:scalar[kind][2]},
                      'primitive11':{channel:scalar[kind][4]},'lower11':{channel:scalar[kind][5]},'upper11':{channel:scalar[kind][3]}}
            for role,desired in expected.items():
                support=[i for i,x in enumerate(record[role]) if x['numerator']]
                if support!=sorted(desired):raise ArithmeticError('Bank vector support differs')
                for i,pair in desired.items():
                    if not same(pair,portable(record[role][i])):raise ArithmeticError('Bank vector coefficient differs')
                    if same((plus(pair[0],pair[1]),pair[1]),portable(record[role][i])):raise ArithmeticError('Mutation escaped')
                    mutations+=1
            checked.append(index)
    report=dict(status='exact_12_born_source_lean_vector_bindings',source_bank_rows=sorted(checked),mutations_rejected=mutations,
        portable_bank_sha256=hashlib.sha256(bankpath.read_bytes()).hexdigest(),lean_sources={key:dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for key,p in paths.items()},
        remaining_born_rows=10)
    (OUT/'actual_raw9_born_diagonal12_lean_readback.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))


if __name__=='__main__':main()
