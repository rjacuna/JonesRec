"""Draw the certified integer-grid PLink projection as a standalone SVG."""
import json
from pathlib import Path
H=Path(__file__).resolve().parent
r=json.loads((H/'exact_knot_minimizer.json').read_text());pts=r['vertices'];arrows=r['arrows']
def p(i):return 40+pts[i][0]*6,75+pts[i][1]*6
def line(a,b,color,width):return f'<path d="M {a[0]} {a[1]} L {b[0]} {b[1]}" stroke="{color}" stroke-width="{width}" fill="none" stroke-linecap="round"/>'
s=['<svg xmlns="http://www.w3.org/2000/svg" width="580" height="535" viewBox="0 0 580 535">','<rect width="580" height="535" fill="white"/>','<g font-family="system-ui,sans-serif"><text x="40" y="35" font-size="22" fill="#102a43">8₁₁: minimum crossing-graph width 4</text><text x="40" y="60" font-size="13" fill="#52606d">Integer-grid projection · eight crossings · closed knot</text>']
for x in range(10,71,10):s.append(line((40+x*6,135),(40+x*6,435),'#e4e9ef',1))
for y in range(10,61,10):s.append(line((100,75+y*6),(460,75+y*6),'#e4e9ef',1))
for a,b in arrows:s.append(line(p(a),p(b),'#214e80',4))
for under,over,virtual,label in r['crossing_data']:
 a,b=map(p,arrows[under]);c,d=map(p,arrows[over]);
 x=a[0] if a[0]==b[0] else c[0];y=a[1] if a[1]==b[1] else c[1]
 dx,dy=(10,0) if c[1]==d[1] else (0,10)
 s.append(line((x-dx,y-dy),(x+dx,y+dy),'white',11));s.append(line((x-dx,y-dy),(x+dx,y+dy),'#214e80',4))
 step=r['optimal_order'].index(label)+1
 s.append(f'<text x="{x+9}" y="{y-9}" font-size="13" font-weight="600" fill="#aa3422">{step}</text>')
s.extend(['<text x="40" y="478" font-size="13" fill="#102a43">Red labels: processing order. Edge cuts: 4, 4, 4, 4, 4, 4, 4, 0.</text>','<text x="40" y="502" font-size="12" fill="#52606d">Width uses the saved crossing order, not a horizontal grid sweep.</text>','<text x="40" y="520" font-size="12" fill="#52606d">Handlebody punctures, peripheral ribbons and slides are not shown.</text></g></svg>'])
(H/'8_11_width4.svg').write_text('\n'.join(s)+'\n')
