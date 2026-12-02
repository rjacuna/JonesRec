"""An orbitable slide, its punctured-disk drawing, and the sweep of that drawing."""
from bisect import bisect_right
import html
import json
from fractions import Fraction as F


def planar_slide_sweep(record):
    from vertex_perturbation import horizontal_vertex
    from jonesrec.visualization.planar._diagrams import projection, edge_svg
    from jonesrec.morse_comparison import MorseDiagram

    options = record['options']
    side, colors = options['fixed'], options['colors']
    curves = []
    points, arrows, roles = [], [], []
    for i, raw in enumerate(record['curves']):
        polygon = [horizontal_vertex(tuple(map(F, p)), offset=i) for p in raw]
        role = 'gamma' if i else side
        # The last three edges of the closure form the common connector.
        inks = [colors[role]] * len(polygon)
        if i == 0:
            inks[-3:] = [colors['connector']] * 3
        curves.append(dict(points=polygon, color=colors[role], segment_colors=inks))
        base = len(points)
        for j, (x, y, _) in enumerate(polygon):
            points.append((x, -y))  # MorseDiagram takes screen y increasing downwards.
            arrows.append((base+j, base+(j+1)%len(polygon)))
            roles.append(role)

    edges, intersections, camera = projection(curves, camera=(F(0), F(0)))
    if camera != (0, 0):
        raise ValueError('The punctured-disk projection is degenerate for these dimensions.')
    crossings = [(under, j if under == i else i, False, k)
                 for k, (i, _, j, _, under) in enumerate(intersections)]
    punctures = [{'id': 1, 'point': (1, -1)}, {'id': 2, 'point': (5, -1)}]
    layout = dict(points=points, arrows=arrows, arrow_roles=roles, crossings=crossings,
                  punctures=punctures)
    word = MorseDiagram.from_layout(layout, crossing_count=len(crossings), title='Planar slide closure')

    def screen(p):
        return (22+100*float(p[0]), 225-100*float(p[1]))
    drawing = edge_svg(edges, intersections, screen, thickness=2.6)
    for label, x in [('0', 1), ('0′', 5)]:
        px, py = screen((x, 1))
        drawing += (f'<circle cx="{px}" cy="{py}" r="4" fill="white" stroke="#222"/>'
                    f'<text x="{px+6}" y="{py-6}" font-size="14">{label}</text>')
    # Choose regular levels between events, avoiding ordinary vertices too.
    levels = sorted({-y + word.shear*x for x,y in points} | set(word.event_heights))
    cuts = [levels[0]-F(1,50)]
    for h in word.event_heights[:-1]:
        cuts.append((h + levels[bisect_right(levels,h)])/2)
    cuts.append(levels[-1]+F(1,50))
    return dict(drawing=drawing, events=word.events, heights=list(map(float,cuts)),
                shear=float(word.shear))


def three_panel_view(scene, record):
    from IPython.display import HTML
    from pathlib import Path
    from ._fusion_tree_word import render_source
    view = scene._rich_repr_threejs(online=False, frame=False, projection='orthographic',
                                    aspect_ratio=[1,1,1]).html.get_str()
    # The Sage iframe owns OrbitControls. Send the actual world-to-camera
    # transform after each camera change, including wheel zoom and pan.
    view = view.replace('</body>', """<script>
function publishView(){
 camera.updateMatrixWorld();
 parent.postMessage({type:'slide-camera',matrix:camera.matrixWorldInverse.toArray(),
                     scale:a.slice(),zoom:camera.zoom,frustum:[camera.left,camera.right,camera.bottom,camera.top]},'*');
}
controls.addEventListener('change',publishView);
window.addEventListener('resize',publishView);
window.addEventListener('message',e=>{if(e.source===parent && e.data==='request-slide-camera')publishView();});
publishView();
</script></body>""")
    panel = Path(__file__).with_name('slide_three_views.html').read_text()
    panel = (panel.replace('SLIDE_NAME',record['options']['fixed'].title()+' slide in Lê’s box')
             .replace('FUSION_TREE_JS',render_source())
             .replace('RECORD_JSON',json.dumps(record,default=float).replace('<',r'\u003c'))
             .replace('SCENE_HTML',html.escape(view,quote=True)))
    return HTML('<iframe title="Slide and planar Morse word" sandbox="allow-scripts allow-downloads" '
                'style="width:100%;height:640px;border:0" srcdoc="'+html.escape(panel,quote=True)+'"></iframe>')
