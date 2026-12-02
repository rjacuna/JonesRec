"""Export the peripheral box-net family with knot reference and γ-copies.

Usage: sage -python -m jonesrec.box_net_gallery 8_11 --count 14
"""
import argparse
import html
import json
from pathlib import Path
import shutil
import subprocess
import zipfile


def export_box_nets(knot, directory, *, count=14, scale=25, previews=True, face_labels=False):
    """Write SVG/PDF nets, optional PNG previews, and an HTML gallery.

    ``knot`` can be a Knot instance or a standard knot name. Rendering the
    preview images uses Poppler's pdftoppm; SVG and PDF need no external viewer.
    Face names, seam letters, and fold-back annotations require face_labels=True.
    """
    from .api import Knot
    if isinstance(knot,str):knot=Knot(knot)
    directory=Path(directory).expanduser()
    directory.mkdir(parents=True,exist_ok=True)
    if previews and not shutil.which('pdftoppm'):
        raise RuntimeError('PNG previews require pdftoppm; use previews=False for SVG/PDF only.')
    rows=[]
    for side,power,net in knot.box_nets(count=count,scale=scale,face_labels=face_labels):
        stem=f'{side}_{power:02d}_net'
        net.save(directory/(stem+'.svg'))
        net.save(directory/(stem+'.pdf'))
        if previews:
            subprocess.run(['pdftoppm','-scale-to','3200','-singlefile','-png',
                            str(directory/(stem+'.pdf')),str(directory/stem)],check=True,
                           stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
        row=dict(side=side,power=power,stem=stem,page_size_mm=net.page_size)
        rows.append(row)
        print(f'{side}: {power} γ-copies exported',flush=True)
    metadata=dict(count=count,face_labels=bool(face_labels),panels=rows,
                  reference='Original knot shown in blue on every net.',
                  basis_display='Parallel γ-copies separated vertically by a display isotopy; source coordinates unchanged.')
    (directory/'manifest.json').write_text(json.dumps(metadata,indent=2)+'\n')
    parts=['<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width">',
           '<title>Peripheral box nets</title>',
           '<style>body{font:16px system-ui;color:#203e64;margin:2rem}section{display:grid;grid-template-columns:repeat(auto-fit,minmax(420px,1fr));gap:1.5rem}article{border:1px solid #ccd7e3;border-radius:8px;padding:1rem}img{width:100%}a{color:#17658c}</style>',
           '<h1>Peripheral box nets</h1><p>Blue: original knot. Orange: λ. Purple: λ + μ. Teal: γ-copies. Gaps mark underpasses.</p>',
           '<p><a href="#U">λ family</a> · <a href="#V">λ + μ family</a> · <a href="box_nets.zip">Download all nets</a></p>']
    for side,label in [('U','λ'),('V','λ + μ')]:
        parts.append(f'<h2 id="{side}">{label}</h2><section>')
        for row in rows:
            if row['side']!=side:continue
            n=row['stem'];power=row['power']
            src=n+('.png' if previews else '.svg')
            parts.append(f'<article><h3>{label} · {power} '+('copy' if power==1 else 'copies')+f' of γ</h3><a href="{n}.svg"><img loading="lazy" src="{src}"></a><p><a href="{n}.svg">Zoomable SVG</a> · <a href="{n}.pdf">Printable PDF</a></p></article>')
        parts.append('</section>')
    (directory/'index.html').write_text('\n'.join(parts))
    with zipfile.ZipFile(directory/'box_nets.zip','w',zipfile.ZIP_DEFLATED) as archive:
        for row in rows:
            for ext in ('.svg','.pdf'):
                path=directory/(row['stem']+ext)
                archive.write(path,path.name)
        archive.write(directory/'manifest.json','manifest.json')
    if previews:
        from PIL import Image,ImageOps
        for side in ('U','V'):
            selected=[r for r in rows if r['side']==side]
            cols=2;w,h=1000,750
            sheet=Image.new('RGB',(cols*w,h*((len(selected)+cols-1)//cols)),'white')
            for i,row in enumerate(selected):
                with Image.open(directory/(row['stem']+'.png')) as image:
                    thumb=ImageOps.contain(image,(w-8,h-8))
                    sheet.paste(thumb,((i%cols)*w+(w-thumb.width)//2,(i//cols)*h+(h-thumb.height)//2))
            sheet.save(directory/(side+'_overview.png'))
    return directory/'index.html'


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('knot')
    parser.add_argument('--count',type=int,default=14)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--face-labels',action='store_true',help='Show face names, seam letters, and fold-back annotations.')
    args=parser.parse_args(argv)
    output=args.output or Path('out/diagrams')/(args.knot+'_box_net_family')
    print(export_box_nets(args.knot,output,count=args.count,face_labels=args.face_labels))


if __name__=='__main__':main()
