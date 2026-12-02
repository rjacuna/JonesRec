"""Pretty-print an actual colored Morse evaluation, with every summand.

sage -python twobridge/trace_morse.py word.json --colors 1 --punctures 2 2 0 \
    --output out/calculation

word.json is the diagram dictionary returned by compile_morse. Outputs are
exact JSON, readable text, and a standalone LaTeX document. No checkpoints
are skipped and no coefficient is left unevaluated.
"""
import argparse
import json
import sys
from pathlib import Path
from fusion_trace import FusionTrace,LATEX_PREAMBLE
from punctured_fusion import evaluate


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word',type=Path)
    parser.add_argument('--colors',nargs='+',type=int,required=True)
    parser.add_argument('--punctures',nargs=3,type=int,metavar=('A','B','C'))
    parser.add_argument('--symbolic',action='store_true',help='formal punctures (a,a), total 2b; u=t^a, v=t^b')
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    diagram=json.loads(args.word.read_text())
    if args.symbolic:
        if args.punctures is not None:parser.error('choose --symbolic or --punctures')
        if any(c!=1 for c in args.colors):parser.error('symbolic backend requires color-1 moving components')
        sys.path.insert(0,str(Path(__file__).resolve().parent/'symbolic_fusion_runtime'))
        import generic as G
        trace=FusionTrace(label_names=('a','b'))
        boundary=(G.aa,G.aa);vector={(G.bb+G.bb,):G.F(1)}
        for n,event in enumerate(diagram['instructions'],1):
            # The generic backend takes a fundamental cup without a component index.
            event=event[:2] if event[0]=='cup' else event
            trace.begin(n,event,boundary,vector)
            boundary,vector=G.serial_step(boundary,vector,event,observer=trace.contribution)
            trace.end(boundary,vector)
        if boundary!=(G.aa,G.aa) or set(vector)-{(G.bb+G.bb,)}:
            raise ValueError('invalid symbolic relative closure')
        value=vector.get((G.bb+G.bb,),G.F(0))
    else:
        if args.punctures is None:parser.error('--punctures or --symbolic is required')
        trace=FusionTrace()
        value,_=evaluate(diagram,args.colors,*args.punctures,trace=trace)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    trace.write_json(str(args.output)+'.json')
    Path(str(args.output)+'.txt').write_text(trace.text())
    note=(r'Formal colors $(a,a,2b)$, with $u=t^a$, $v=t^b$.' if args.symbolic else
          'Puncture and total colors: '+str(tuple(args.punctures))+'.')
    Path(str(args.output)+'.tex').write_text(LATEX_PREAMBLE+note+trace.latex()+r'\end{document}'+'\n')
    print('Exact result:',value)


if __name__=='__main__':main()
