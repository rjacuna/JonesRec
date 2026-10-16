"""Reuse an existing compatible SnapPy installation without downloading it."""
import argparse
import importlib.metadata
from pathlib import Path
import re
import sys


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('destination',type=Path)
    args=parser.parse_args()
    source=args.source.resolve();destination=args.destination.resolve()
    wanted={'snappy','spherogram','fxrays','cypari','low-index','knot-floer-homology',
            'snappy-manifolds','plink','tkinter-gl','pyx','pypng'}
    normalize=lambda x:re.sub(r'[-_.]+','-',x).lower()
    distributions={normalize(d.metadata['Name']):d for d in importlib.metadata.distributions(path=[str(source)])}
    if wanted-distributions.keys():raise RuntimeError('missing installed distributions: '+str(wanted-distributions.keys()))
    paths=set()
    for name in wanted:
        dist=distributions[name]
        for item in dist.files or []:
            top=Path(str(item)).parts[0]
            if top in ('.','..','__pycache__'):continue
            paths.add(source/top)
    # Check the existing extension ABI before making any filesystem changes.
    for path in paths:
        if path.is_file() and 'cpython-' in path.name and sys.implementation.cache_tag not in path.name:
            raise RuntimeError('extension ABI differs: '+str(path))
    destination.mkdir(parents=True,exist_ok=True)
    for path in sorted(paths):
        target=destination/path.name
        if not path.exists():continue
        if target.exists() or target.is_symlink():
            if target.resolve()!=path:raise FileExistsError(target)
        else:target.symlink_to(path,target_is_directory=path.is_dir())
    print('Reused installed SnapPy distributions from',source)


if __name__=='__main__':main()
