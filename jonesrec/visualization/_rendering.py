"""Pixel-space checks shared by the notebook diagram renderers."""
import math


def positive(value,name):
    value=float(value)
    if not math.isfinite(value) or value<=0:raise ValueError(f'{name} must be positive and finite.')
    return value


def fit_planar(fig,ax,points,*,min_clearance,stroke_width):
    """Enlarge the canvas until distinct grid coordinates have pixel clearance."""
    import numpy as np
    gaps=[]
    for axis in (0,1):
        values=sorted(set(float(p[axis]) for p in points))
        gaps.extend(b-a for a,b in zip(values,values[1:]) if b-a>1e-8)
    step=min(gaps,default=20.)
    fig.canvas.draw()
    scale=np.linalg.norm(ax.transData.transform((1,0))-ax.transData.transform((0,0)))
    ink_px=stroke_width*fig.dpi/72
    required=ink_px+4*(min_clearance+1)
    factor=max(1.,required/(step*scale))
    if factor>1:
        size=fig.get_size_inches()*factor
        if np.prod(size*fig.dpi)>120_000_000:
            raise ValueError('The requested pixel clearance needs an image larger than 120 megapixels; reduce dpi or min_clearance.')
        fig.set_size_inches(size);fig.canvas.draw()
    scale=np.linalg.norm(ax.transData.transform((1,0))-ax.transData.transform((0,0)))
    return scale,step


def check_crossings(fig,ax,crossings,*,stroke_width,min_clearance):
    """Check overpassing ink and white gaps on both sides at the final DPI."""
    import numpy as np
    fig.canvas.draw();image=np.asarray(fig.canvas.buffer_rgba());height,width=image.shape[:2]
    ink=stroke_width*fig.dpi/72
    offset=ink/2+(min_clearance+1)/2
    checks=[]
    def patch(p):
        x,y=np.round(p).astype(int);y=height-1-y
        return image[max(0,y-1):min(height,y+2),max(0,x-1):min(width,x+2),:3]
    for center,over_direction,label in crossings:
        p=ax.transData.transform(center);u=np.asarray(over_direction,dtype=float)
        u/=np.linalg.norm(u);v=np.array([-u[1],u[0]])
        whites=[int(np.max(np.min(patch(p+sign*offset*v),axis=2))) for sign in (-1,1)]
        dark=float(np.min(np.mean(patch(p),axis=2)))
        checks.append({'crossing':label,'overpass_min_rgb':dark,'underpass_white':whites})
    failures=[r['crossing'] for r in checks if min(r['underpass_white'])<245 or r['overpass_min_rgb']>=245]
    return {'dpi':fig.dpi,'minimum_clearance_px':min_clearance,'crossings_checked':len(checks),
            'crossings':checks,'failed_crossings':failures,'passed':not failures}


def fit_puncture_labels(fig, ax, labels, arrows, points, *, stroke_width, min_clearance):
    """Fit marker and label ink inside the invisible routing squares.

    Grid reservations do the routing. This final pixel-space check accounts
    for font metrics and marker size at the requested DPI and canvas size.
    """
    if not labels:return []
    import numpy as np
    from jonesrec.visualization.planar._punctured_layout import rectangle_clearance
    for _ in range(4):
        fig.canvas.draw();renderer=fig.canvas.get_renderer();factor=1.
        padding=stroke_width*fig.dpi/144+min_clearance
        scale=np.linalg.norm(ax.transData.transform((1,0))-ax.transData.transform((0,0)))
        for dot,text in labels:
            x,y=ax.transData.transform(dot['point'])
            left,bottom,right,top=dot['keepout']
            corners=ax.transData.transform([(left,bottom),(right,top)])
            lo=np.min(corners,axis=0);hi=np.max(corners,axis=0)
            box=text.get_window_extent(renderer)
            radius=math.sqrt(40)*fig.dpi/144
            needs=(max(x-box.x0,radius)+padding,max(box.x1-x,radius)+padding,
                   max(y-box.y0,radius)+padding,max(box.y1-y,radius)+padding)
            available=(x-lo[0],hi[0]-x,y-lo[1],hi[1]-y)
            factor=max(factor,*[need/space for need,space in zip(needs,available)])
            clearance=min(rectangle_clearance(points[a],points[b],dot['keepout']) for a,b in arrows)
            if clearance<=0:raise ValueError('A strand enters a puncture keep-out square.')
            factor=max(factor,padding/(clearance*scale))
        if factor<=1.000001:break
        size=fig.get_size_inches()*factor*1.02
        if np.prod(size*fig.dpi)>120_000_000:
            raise ValueError('Puncture label clearance needs an image larger than 120 megapixels.')
        fig.set_size_inches(size)
    fig.canvas.draw();renderer=fig.canvas.get_renderer()
    scale=np.linalg.norm(ax.transData.transform((1,0))-ax.transData.transform((0,0)))
    checks=[]
    for dot,text in labels:
        left,bottom,right,top=dot['keepout']
        corners=ax.transData.transform([(left,bottom),(right,top)])
        lo=np.min(corners,axis=0);hi=np.max(corners,axis=0)
        label=text.get_window_extent(renderer)
        clearances=[rectangle_clearance(points[a],points[b],dot['keepout']) for a,b in arrows]
        inside=(label.x0>=lo[0]+min_clearance and label.x1<=hi[0]-min_clearance
                and label.y0>=lo[1]+min_clearance and label.y1<=hi[1]-min_clearance)
        clearance=min(clearances,default=float('inf'))
        ink_clearance=float(clearance*scale-stroke_width*fig.dpi/144)
        if not inside or ink_clearance<min_clearance:
            raise ValueError('A strand or label violates a puncture keep-out square.')
        checks.append({'id':dot['id'],'label':dot['label'],'keepout':dot['keepout'],
                       'label_inside':bool(inside),'strand_clearance_px':ink_clearance})
    return checks
