"""Exact, replayable arithmetic reports from the colored Morse evaluator.

Internal Kauffman variable A is printed as manuscript t. F labels are the
six arguments of KL.recouple in their actual call order; no symbolic 6j
coefficient is left to evaluate. No quantum-group coordinates are used.
"""
import json
from pathlib import Path
from sage.all import latex
from fusion_tangle import KL


def scalar(value):
    return str(value).replace('A','t')


def tex(value):
    return str(latex(value)).replace('A','t')


class FusionTrace:
    """Collect input states, every local summand, and output accumulators."""
    def __init__(self,label_names=None):
        self.steps=[]
        self.label_names=label_names

    def label(self,value):
        if self.label_names and isinstance(value,tuple):
            pieces=[]
            for coefficient,name in zip(value,(*self.label_names,'')):
                if coefficient:
                    magnitude=abs(coefficient)
                    term=(str(magnitude) if magnitude!=1 or not name else '')+name
                    pieces.append(('-' if coefficient<0 else '+')+term)
            return ''.join(pieces).lstrip('+') or '0'
        return str(value)

    def state(self,values):
        return '('+', '.join(self.label(x) for x in values)+')'

    def begin(self,index,instruction,boundary,vector):
        self.current={'index':index,'instruction':list(instruction),
                      'input_boundary':tuple(boundary),'input':dict(vector),
                      'contributions':[]}
        self.steps.append(self.current)

    def contribution(self,source,target,value,factors):
        product=value
        for _,_,factor in factors:product*=factor
        self.current['contributions'].append({'source':source,'target':target,
            'input_value':value,'factors':factors,'product':product})

    def end(self,boundary,vector):
        sums={}
        for entry in self.current['contributions']:
            target=entry['target']
            if target is not None:sums[target]=sums.get(target,0)+entry['product']
        sums={s:v for s,v in sums.items() if v}
        if sums!=vector:raise AssertionError('trace summands disagree with evaluator')
        self.current.update(output_boundary=tuple(boundary),output=dict(vector))

    def as_dict(self):
        def vector(v):return [{'state':list(s),'value':scalar(x)} for s,x in sorted(v.items())]
        result=[]
        for step in self.steps:
            row={k:v for k,v in step.items() if k not in ('input','output','contributions')}
            row.update(input=vector(step['input']),output=vector(step['output']))
            row['contributions']=[{'source':c['source'],'target':c['target'],
                'input_value':scalar(c['input_value']),'product':scalar(c['product']),
                'factors':[{'name':n,'labels':a,'value':scalar(v)} for n,a,v in c['factors']]}
                for c in step['contributions']]
            result.append(row)
        return {'schema':1,'variable':'t','label_coordinates':list(self.label_names)+['1'] if self.label_names else None,'steps':result}

    def write_json(self,path):
        Path(path).write_text(json.dumps(self.as_dict(),indent=2)+'\n')

    def text(self):
        lines=['Colored Morse evaluation; internal A is printed as t.']
        for step in self.steps:
            lines += ['',f"Step {step['index']}: {step['instruction']}",
                      f"Boundary {self.state(step['input_boundary'])} -> {self.state(step['output_boundary'])}"]
            for c in step['contributions']:
                lines.append(f"  {self.state(c['source'])} -> {self.state(c['target']) if c['target'] is not None else 'discarded'}: input = {scalar(c['input_value'])}")
                for name,labels,value in c['factors']:
                    lines.append(f'    {name}{self.state(labels)} = {scalar(value)}')
                lines.append('    contribution = '+scalar(c['product']))
            lines.append('  Sum contributions with the same target; discard zero totals:')
            for s,v in sorted(step['output'].items()):lines.append(f'    {self.state(s)}: {scalar(v)}')
        return '\n'.join(lines)+'\n'

    def latex(self,details=True):
        """A body fragment. Requires amsmath and graphicx; uses TraceMath."""
        lines=[]
        def math(s):lines.append(r'\TraceMath{'+s+'}')
        for step in self.steps:
            n=step['index'];event=step['instruction']
            lines.append(r'\paragraph{Letter '+str(n)+': '+str(event[0])+'.}')
            math(r'\text{boundary: }'+self.state(step['input_boundary'])+r'\longrightarrow '+self.state(step['output_boundary']))
            if details:
                for c in step['contributions']:
                    math(self.state(c['source'])+r'\longrightarrow '+(self.state(c['target']) if c['target'] is not None else r'\text{discarded}'))
                    math(r'\text{incoming coefficient}='+tex(c['input_value']))
                    for name,labels,value in c['factors']:
                        math(r'\mathrm{'+name.replace(' ','\ ')+r'}_{'+','.join(map(self.label,labels))+'}='+tex(value))
                    math(r'\text{contribution}='+tex(c['product']))
            lines.append('Adding contributions with the same target gives the complete nonzero accumulator:')
            for state,value in sorted(step['output'].items()):
                math('v_{'+str(n)+'}'+self.state(state)+'='+tex(value))
        return '\n'.join(lines)+'\n'


LATEX_PREAMBLE=r'''\documentclass[10pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,graphicx}
\newsavebox{\tracebox}
\newcommand{\TraceMath}[1]{\par\smallskip\sbox{\tracebox}{$\displaystyle #1$}%
\noindent\ifdim\wd\tracebox>\linewidth\resizebox{\linewidth}{!}{\usebox{\tracebox}}%
\else\usebox{\tracebox}\fi\par\smallskip}
\begin{document}
'''
