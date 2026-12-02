"""Export verified braid presentations for the browser fusion evaluator (sage -python)."""
import csv
import json
from pathlib import Path

import database_knotinfo
from export_objects import asset, laurent, parse_poly, read_database
from spherogram import Link


def main():
    source = next(Path(database_knotinfo.__file__).parent.rglob('knotinfo_data_complete.csv'))
    presentations = {}
    with source.open() as handle, read_database('jonesrec.sqlite') as db:
        rows = csv.DictReader(handle, delimiter='|')
        next(rows)
        for row in rows:
            if not 0 < int(row['crossing_number']) <= 10:
                continue
            knot = row['name']
            word = json.loads(row['braid_notation'])
            if word and isinstance(word[0], list):
                word = min(word, key=lambda braid: (max(map(abs, braid)), len(braid)))
            link = Link(braid_closure=word)
            if len(link.link_components) != 1:
                raise ValueError(f'Expected a knot for {knot}')
            stored = db.execute('SELECT value FROM honest WHERE knot=? AND n=2', (knot,)).fetchone()
            target = laurent(parse_poly(stored[0])) if stored else laurent(row['jones_polynomial'].replace('t', 'q').strip())
            value = laurent(link.jones_polynomial(new_convention=False).dict())
            if value != target:
                if value(target.parent().gen()**-1) != target:
                    raise ValueError(f'Braid does not reproduce J(2) of {knot}')
                word = [-letter for letter in word]
            presentations[knot] = {'method': 'fusion', 'word': word}
    if len(presentations) != 249:
        raise ValueError('Incomplete braid catalog')
    asset('', 'fusion', presentations)
    print(f'Verified {len(presentations)} Rolfsen braid presentations.')


if __name__ == '__main__':
    main()
