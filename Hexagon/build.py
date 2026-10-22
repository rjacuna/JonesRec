#!/usr/bin/env python3
"""Build the collection and independent notes from the same editable bodies."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / 'build'
PDF = ROOT / 'pdf'


def compile_tex(source, output):
    output.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(
        ['latexmk', '-pdf', '-interaction=nonstopmode', '-halt-on-error',
         '-file-line-error', '-outdir=' + str(output), str(source)],
        cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (output / 'build-output.txt').write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(result.stdout[-7000:])
    return output / (source.stem + '.pdf')


def standalone(body):
    source = body.read_text()
    number = int(body.name.split('-')[0])
    # Only references outside the current note use the collection's labels.
    own = set(re.findall(r'\\label\{([^}]+)\}', source))
    source = re.sub(r'(\\(?:eq)?ref)\{([^}]+)\}',
                    lambda m: m[1]+'{'+('' if m[2] in own else 'all-')+m[2]+'}', source)
    generated = BUILD / 'bodies' / body.name
    generated.parent.mkdir(parents=True, exist_ok=True)
    generated.write_text(source)
    keys=set()
    for citation in re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}', source):
        keys.update(citation.split(','))
    entries=re.findall(r'(\\bibitem(?:\[[^]]*\])?\{([^}]+)\}.*?)(?=\\bibitem|\\end\{thebibliography\})',
                       (ROOT/'references.tex').read_text(), re.S)
    bibliography=('\\begin{thebibliography}{MV94}\n'+''.join(item for item,key in entries if key in keys)+'\\end{thebibliography}\n') if keys else ''
    wrapper=BUILD/'wrappers'/body.name
    wrapper.parent.mkdir(parents=True, exist_ok=True)
    wrapper.write_text('\\input{preamble.tex}\n\\usepackage{xr}\n'
                       '\\externaldocument[all-]{build/notes}\n'
                       '\\begin{document}\n\\setcounter{section}{'+str(number-1)+'}\n'
                       '\\input{build/bodies/'+body.name+'}\n'+bibliography+'\\end{document}\n')
    result=compile_tex(wrapper,BUILD/'individual'/body.stem)
    target=PDF/result.name
    shutil.copyfile(result,target)
    return target


def main():
    PDF.mkdir(exist_ok=True)
    shutil.copyfile(compile_tex(ROOT/'notes.tex',BUILD), ROOT/'notes.pdf')
    bodies=sorted((ROOT/'notes').glob('*.tex'))
    with ThreadPoolExecutor(max_workers=4) as pool:
        for target in pool.map(standalone,bodies):
            print(target.relative_to(ROOT),flush=True)
    print('Built collection and',len(bodies),'individual notes.',flush=True)

if __name__=='__main__':main()
