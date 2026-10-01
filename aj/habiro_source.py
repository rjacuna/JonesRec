"""Presentation-derived source for C(k), the sequence acted on by Hhat.

Inverse Newton kernel at nodes q^(i+1)+q^(-i-1), q=A^-4:
  w(k,i)=(-1)^(k+i)[i+1][2i+2] /
         ((A^2-A^-2)^(2k) [k-i]! [k+i+2]!).
Thus C(k)=sum_{i=0}^k w(k,i) J(i+1). No guessed recurrence is used.
The factorial expression is checked algebraically at finite indices by tests;
the general Lean inverse theorem currently uses the product denominator.
"""
from knot_sum import Compiler,Expr,var,node,qfac,serialize


def substitute(e,name,replacement):
    if e.op=='var': return replacement if e.args[0]==name else e
    if e.op=='int': return e
    if e.op=='sum':
        binder,*rest=e.args
        if binder==name: raise ValueError('substitution would cross a shadowing binder')
        return Expr('sum',(binder,*(substitute(a,name,replacement) for a in rest)))
    return Expr(e.op,tuple(substitute(a,name,replacement) for a in e.args))


def kernel(k,i):
    return (node('sign',k+i)*node('qint',i+1)*node('qint',2*i+2)*
            node('dPow',-2*k)/(qfac(k-i)*qfac(k+i+2)))


def compile_habiro(word,strands,closure='plat'):
    compiler=Compiler()
    jones=compiler.compile(word,strands,closure)
    i=compiler.fresh('h');k=var('n')
    root=compiler.summation(i,0,k+1,1,kernel(k,i)*substitute(jones,'n',i))
    return root


def main():
    import argparse,json
    from pathlib import Path
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--word',required=True)
    ap.add_argument('--strands',type=int,required=True)
    ap.add_argument('--closure',choices=['plat','markov'],default='plat')
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args();word=list(map(int,a.word.split(',')))
    root=compile_habiro(word,a.strands,a.closure)
    data=serialize(root)
    data.update(sequence='C(k)',color='k=n; inner Jones color=i+1',
                word=word,strands=a.strands,closure=a.closure,
                operator='Hhat; (Q C)(k)=q^k C(k)',
                status='generated_source_expression',recurrence_certified=False)
    a.out.parent.mkdir(parents=True,exist_ok=True)
    a.out.write_text(json.dumps(data,indent=2)+'\n')
    print('Compiled Habiro source:',len(data['nodes']),'DAG nodes')

if __name__=='__main__': main()
