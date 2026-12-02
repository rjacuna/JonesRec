(() => {
  'use strict';

  function element(tag, text) {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    return node;
  }

  const power = (symbol, n) => n === 1 ? symbol :
    symbol + '^' + (n < 0 ? '(' + n + ')' : n);

  function polynomial(terms, variables, latex = false) {
    return terms.map((term, i) => {
      const coefficient = String(term.at(-1));
      const negative = coefficient.startsWith('-');
      const value = negative ? coefficient.slice(1) : coefficient;
      const factors = variables.flatMap((variable, j) => {
        const n = term[j];
        if (!n) return [];
        return [latex ? variable + (n === 1 ? '' : '^{'+n+'}') : power(variable,n)];
      });
      if (!factors.length || value !== '1') factors.unshift(value);
      return (negative ? (i ? ' - ' : '-') : i ? ' + ' : '') + factors.join(latex ? '' : '*');
    }).join('') || '0';
  }

  function sageTerms(terms) {
    const lines = [];
    for (let i = 0; i < terms.length; i += 6) {
      lines.push(terms.slice(i,i+6).map(term => '(' + term.join(', ') + '),').join(' '));
    }
    return lines.join('\n  ');
  }

  function wolframClear(names) {
    // RISCComb exports a locked q. Clear a worksheet's q without touching it.
    return 'ClearAll[' + names.map(name => name === 'q' ? '"Global`q"' : name).join(', ') + '];';
  }

  function operatorCode({name, variables:[parameter,multiplier], shift, scale, groups}, format) {
    const factor = power(parameter,scale);
    const index = name.startsWith('H') ? 'k' : 'n';
    const atIndex = parameter + '^' + (scale === 1 ? index : '(' + scale + '*' + index + ')');
    if (format === 'sage') {
      const list = groups.map(group => group.length ? `coefficient([
  ${sageTerms(group)}
])` : 'R.zero()').join(',\n  ');
      return `from sage.all import QQ, PolynomialRing, LaurentPolynomialRing
from ore_algebra import OreAlgebra

K = PolynomialRing(QQ, "${parameter}").fraction_field()
${parameter} = K.gen()
R = PolynomialRing(K, "${multiplier}")
${multiplier} = R.gen()
O = OreAlgebra(R, ("${shift}", {${multiplier}: ${factor.replace('^','**')}*${multiplier}}, {}))
${shift} = O.gen()
T = LaurentPolynomialRing(QQ, "${parameter}")

# Each tuple is (parameter exponent, multiplier exponent, coefficient).
def coefficient(terms):
    by_multiplier = {}
    for a, b, c in terms:
        by_multiplier.setdefault(b, {})[a] = c
    return R({b: K(T(part)) for b, part in by_multiplier.items()})

${name} = O([
  ${list}
])

# ${name}(values) applies the operator to a list indexed from 0.${index === 'n' ?
  '\n# If values start at J(1), prepend None and discard the first output.' : ''}
`;
    }
    const shiftName = shift + 'shift';
    const expr = groups.flatMap((group,j) => {
      if (!group.length) return [];
      const coeff = polynomial(group,[parameter,multiplier]);
      return [j ? '(' + coeff + ')*' + power(shiftName,j) : '(' + coeff + ')'];
    }).join(' +\n  ') || '0';
    const custom = scale === 1 ? '' : `OreSigma[JonesRecShift[x_, a_, i_]] := (# /. {x -> a^(-2)*x, i -> i + 1}) &;
OreDelta[JonesRecShift[_, _, _]] := 0 &;
OreAction[JonesRecShift[x_, a_, i_]] := OreSigma[JonesRecShift[x, a, i]];
`;
    const generator = scale === 1 ? `QS[${multiplier}, ${atIndex}]` :
      `JonesRecShift[${multiplier}, ${parameter}, ${index}]`;
    return `(* In a notebook, evaluate Needs in its own input cell first. *)
Needs["RISC\`HolonomicFunctions\`"];
${wolframClear([parameter,multiplier,index,shiftName])}
${custom}${shiftName} = ${generator};
alg = OreAlgebra[${shiftName}];
${name} = ToOrePolynomial[
  ${expr},
  alg
];

(* ApplyOreOperator[${name}, f[${index}]]${scale === 1 ? '' : ` /. ${multiplier} -> ${atIndex}`} *)
`;
  }

  function setPolynomial({name, variables, terms, code}, format) {
    const expression = () => code ?? polynomial(terms,variables);
    if (format === 'sage') {
      const single = variables.length === 1;
      const gens = variables.join(', ');
      const value = terms ? `R({${single ? 'row[0]' : 'row[:-1]'}: row[-1] for row in [
  ${sageTerms(terms)}
]})` : 'R(' + expression().replaceAll('^','**') + ')';
      return `from sage.all import QQ, LaurentPolynomialRing
R = LaurentPolynomialRing(QQ, names=(${variables.map(v=>JSON.stringify(v)).join(', ')},))
${gens}${variables.length === 1 ? ',' : ''} = R.gens()
${name} = ${value}
`;
    }
    return `${wolframClear([...variables,name])}\n${name} = ${expression()};\n`;
  }

  function exportText(data, format) {
    if (format === 'json') return JSON.stringify(data);
    if (data.type === 'morse') {
      if (format === 'svg') return data.svg;
      const instructions = data.rows.map(({kind,position,sign}) =>
        kind === 'crossing' ? [kind,position+1,sign] : [kind,position]);
      return 'from jonesrec.visualization.slides._fusion_tree_word import FusionTreeWord\n\n' +
        'instructions = ' + JSON.stringify(instructions) + '\n' +
        'input_colors = ' + JSON.stringify(data.boundary) + '\n' +
        'word = FusionTreeWord(instructions, input_colors=input_colors' +
        (data.cut === undefined ? '' : ', cut=' + data.cut) + ')\nword\n';
    }
    if (data.type === 'formula') return data.tex;
    if (format === 'latex') {
      if (data.type === 'operator') {
        const terms = data.groups.flatMap((group,j) => group.map(([p,m,c]) => [p,m,j,c]));
        return data.label + ' = ' + polynomial(terms,[...data.variables,data.shift],true);
      }
      return data.label + ' = ' + (data.tex ?? polynomial(data.terms,data.variables,true));
    }
    if (data.type === 'operator') return operatorCode(data,format);
    return setPolynomial(data,format);
  }

  async function open(label, read, trigger) {
    document.querySelector('.jr-copy-dialog')?.close();
    const dialog = element('dialog');
    dialog.className = 'jr-copy-dialog';
    dialog.setAttribute('aria-labelledby','jr-copy-title');
    const heading = element('h2','Copy ' + label);
    heading.id = 'jr-copy-title';
    const close = element('button','Close');
    const title = element('div');
    title.className = 'jr-copy-title';
    title.append(heading,close);
    const picker = element('label','Format');
    const select = element('select');
    select.disabled = true;
    picker.append(select);
    const output = element('textarea');
    output.readOnly = true;
    output.spellcheck = false;
    output.setAttribute('aria-label','Export text');
    const status = element('span','Reading exact data…');
    status.setAttribute('role','status');
    const copy = element('button','Copy to clipboard');
    copy.disabled = true;
    const footer = element('div');
    footer.className = 'jr-copy-footer';
    footer.append(copy,status);
    dialog.append(title,picker,output,footer);
    document.body.append(dialog);
    close.onclick = () => dialog.close();
    dialog.addEventListener('close', () => {
      dialog.remove();
      trigger?.focus({preventScroll:true});
    }, {once:true});
    dialog.showModal();
    copy.onclick = async () => {
      try {
        await navigator.clipboard.writeText(output.value);
        status.textContent = 'Copied.';
      } catch (_) {
        output.focus();
        output.select();
        status.textContent = document.execCommand('copy') ? 'Copied.' : 'Text selected. Use your device’s Copy command.';
      }
    };
    try {
      const data = await read(() => {
        if (!dialog.open) throw new DOMException('Export closed.','AbortError');
      });
      if (!dialog.open) return;
      const formats = data.type === 'formula' ? [['latex','LaTeX']] : data.type === 'morse' ?
        [['jonesrec','JonesRec (Sage / Python)'],['json','JSON'],...(data.svg ? [['svg','SVG']] : [])] :
        [['sage','SageMath'],['wolfram','Mathematica'],['latex','LaTeX'],...(data.terms || data.groups ? [['json','JSON']] : [])];
      for (const [value,text] of formats) select.add(new Option(text,value));
      select.onchange = () => {
        output.value = exportText(data,select.value);
        output.scrollTop = 0;
        status.textContent = '';
      };
      select.onchange();
      select.disabled = copy.disabled = false;
    } catch (error) {
      if (dialog.open) status.textContent = error.message;
    }
  }

  let touchCopy;
  document.addEventListener('pointerdown', event => {
    if (touchCopy && !touchCopy.contains(event.target)) {
      touchCopy.classList.remove('jr-copy-touched');
      touchCopy = null;
    }
  });

  function attach(container, label, read) {
    container.classList.add('jr-copyable');
    const button = element('button');
    button.className = 'jr-copy-trigger';
    button.type = 'button';
    button.setAttribute('aria-label','Copy ' + label);
    button.setAttribute('aria-haspopup','dialog');
    button.innerHTML = '<svg aria-hidden="true" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><rect x="8" y="8" width="12" height="12" rx="2"/><path d="M16 5a2 2 0 0 0-2-2H5a2 2 0 0 0-2 2v9a2 2 0 0 0 2 2"/></svg>';
    button.onclick = () => open(label,read,button);
    container.append(button);

    container.addEventListener('toggle', event => {
      if (event.target.matches('.jr-operator')) {
        container.classList.toggle('jr-copy-collapsed', !event.target.open);
      }
    }, true);
    container.addEventListener('pointerleave', () => container.classList.remove('jr-copy-collapsed'));

    // Touch users can tap a short expression that has no disclosure triangle.
    container.addEventListener('pointerup',event => {
      if (event.pointerType === 'mouse' || event.target.closest('button, a')) return;
      const expression = container.querySelector('.jr-operator');
      if (!expression || expression.classList.contains('jr-operator-fits')) {
        touchCopy = container;
        container.classList.add('jr-copy-touched');
      }
    });
  }

  window.JRCopy = {attach,open};
})();
