"""Translate a Morse word into a single diagram of composed fusion vertices."""
from html import escape
import json
from pathlib import Path

from jonesrec._notebook import NotebookObject


def render_source():
    return Path(__file__).with_name('fusion_tree.js').read_text()


class FusionTreeWord(NotebookObject):
    """Draw the literal local fusion substitutions in Morse order."""

    def __init__(self, instructions, *, input_colors=('a', 'a'), cut=None):
        active = list(map(str, input_colors))
        self.input_colors = tuple(active)
        self.rows = []
        for kind, raw_position, *details in instructions:
            position = int(raw_position)
            before = active[:]
            row = {'kind': kind, 'before': before, 'position': position}
            if kind == 'crossing':
                position -= 1
                sign, = details
                if not 0 <= position < len(active)-1 or sign not in (-1, 1):
                    raise ValueError('Invalid crossing in Morse word.')
                active[position:position+2] = reversed(active[position:position+2])
                row.update(position=position, sign=int(sign))
            elif kind == 'cup':
                if not 0 <= position <= len(active):
                    raise ValueError('Invalid cup in Morse word.')
                color = str(details[0]) if details else '1'
                active[position:position] = [color, color]
            elif kind == 'cap':
                if not 0 <= position < len(active)-1 or active[position] != active[position+1]:
                    raise ValueError('Invalid cap in Morse word.')
                del active[position:position+2]
            elif kind == 'block_loop':
                count, = details
                if not 0 <= position < position+count <= len(active):
                    raise ValueError('Invalid gamma block in Morse word.')
                row['count'] = int(count)
            else:
                raise ValueError(f'Unknown Morse operation {kind!r}.')
            self.rows.append(dict(row, after=active[:]))
        if cut is not None and not 0 <= cut <= len(self.rows):
            raise ValueError('Cut is outside the Morse word.')
        self.cut = cut
        self.output_colors = tuple(active)

    def __repr__(self):
        return f'FusionTreeWord({len(self.rows)} Morse operations)'

    def _repr_html_(self):
        rows = json.dumps(self.rows).replace('<', r'\u003c')
        input_colors = json.dumps(self.input_colors).replace('<', r'\u003c')
        page = f"""<!doctype html><meta charset="utf-8">
<style>body{{font:14px system-ui;color:#24313c}} svg{{display:block;width:100%;max-width:720px}}
main{{max-width:720px}}</style>
<p>Each crossing resolves through its own summed admissible color <i>e</i>, with the signed braiding eigenvalue on that channel. Cups and caps pass through color 0. The dashed line marks the chosen cut.</p>
<main></main><script>{render_source()}
const rows={rows}, cut={json.dumps(self.cut)}, input={input_colors};
JRMorseViews.fusion(rows,document.querySelector('main'),input,cut);
</script>"""
        return '<iframe title="Fusion diagram of the Morse word" sandbox="allow-scripts" style="width:100%;height:450px;border:0" srcdoc="' + escape(page, quote=True) + '"></iframe>'

    def _rich_repr_(self, display_manager, **kwargs):
        if display_manager.types.OutputHtml in display_manager.supported_output():
            return display_manager.types.OutputHtml(self._repr_html_())
