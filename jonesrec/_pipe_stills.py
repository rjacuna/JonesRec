"""Solid-pipe still rendering of the interactive box's display geometry."""
from fractions import Fraction as F
from pathlib import Path


def save_pipe_still(data,which,path):
    import numpy as np
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.colors import to_rgb
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    from ._box_stills import _projection_layout
    if which not in ('U','V'):raise ValueError("Choose 'U' or 'V'.")
    base,copy,zbase,zcopy,spacing,_,matrix=_projection_layout(data,which)
    core=np.array([[*p,z] for p,z in zip(base,zbase)])@matrix.T
    insertion=np.array([[*p,z] for p,z in zip(copy,zcopy)])@matrix.T
    color={'U':'#c75b12','V':'#7440ac'}[which]
    title={'U':'Longitude · U','V':'Longitude + meridian · V'}[which]
    light=np.array([.3,-.5,.8]);light/=np.linalg.norm(light)


    fig=plt.figure(figsize=(15,7),facecolor='white')
    ax=fig.add_axes([.01,.12,.73,.80],projection='3d');ax.set_proj_type('ortho')
    box=[[(1,0,0),(5,0,0),(5,2,0),(1,2,0)],[(0,0,1),(6,0,1),(6,2,1),(0,2,1)],
         [(1,0,0),(5,0,0),(5,0,1),(1,0,1)],[(1,2,0),(5,2,0),(5,2,1),(1,2,1)],
         [(1,0,0),(1,2,0),(1,2,1),(1,0,1)],[(5,0,0),(5,2,0),(5,2,1),(5,0,1)]]
    ax.add_collection3d(Poly3DCollection(box,facecolors='#e4edf5',edgecolors='#b9cad8',linewidths=.6,alpha=.09,clip_on=False))
    draw_pipes(ax,[(core,'#223b5b'),(insertion,color)],min(.008,spacing*.18))
    ax.set_xlim(-.2,6.2);ax.set_ylim(-.2,2.2);ax.set_zlim(-.1,1.1)
    ax.set_box_aspect((6,2,1),zoom=1.65);ax.view_init(elev=27,azim=-67);ax.set_axis_off()
    detail=fig.add_axes([.76,.2,.22,.64],projection='3d');detail.set_proj_type('ortho')
    from ._parallel_layout import meridian_steps
    turns=int(data['patches'][which]['turns'])
    steps=meridian_steps(turns,.08)
    # The cross-section visits front, side, back, side and front once.
    q=np.array([[off,depth,4*t] for t,off,depth in steps])
    axis=np.array([[0.,0.,0.],[0.,0.,4.]])
    draw_pipes(detail,[(axis,'#223b5b'),(q,color)],.045)
    detail.set_xlim(-1.3,1.3);detail.set_ylim(-1.3,1.3);detail.set_zlim(-.2,4.2)
    detail.set_box_aspect((1,1,2));detail.view_init(elev=8,azim=-70);detail.set_axis_off()
    detail.set_title('Closing strand',fontsize=13,pad=2)
    fig.suptitle(data['knot']+' — '+title,fontsize=23,x=.04,ha='left',y=.97)
    fig.text(.04,.07,'Blue: knot     '+('Orange' if which=='U' else 'Purple')+': insertion',fontsize=12)
    fig.text(.04,.03,'Continuous pipes with round joins; depth shows the crossings.',fontsize=10,color='#637588')
    path=Path(path);fig.savefig(path,dpi=max(180,min(600,len(core)*3)),facecolor='white');plt.close(fig);return path


def draw_pipes(ax,paths,radius):
    import numpy as np
    from matplotlib.colors import to_rgb
    from mpl_toolkits.mplot3d.art3d import Poly3DCollection
    light=np.array([.3,-.5,.8]);light/=np.linalg.norm(light)
    faces=[];colors=[]
    def add(face,normal,rgb):
        faces.append(face);n=np.linalg.norm(normal)
        shade=.65+.35*max(0,float(np.dot(normal/n,light))) if n else .8
        colors.append(tuple(shade*c for c in rgb))
    angles=np.linspace(0,2*np.pi,13)
    for points,c in paths:
        rgb=to_rgb(c)
        for a,b in zip(points,points[1:]):
            direction=b-a;length=np.linalg.norm(direction)
            if length<1e-10:continue
            direction/=length
            reference=np.array([0.,0.,1.]) if abs(direction[2])<.9 else np.array([1.,0.,0.])
            u=np.cross(direction,reference);u/=np.linalg.norm(u);v=np.cross(direction,u)
            ring=np.array([radius*(np.cos(t)*u+np.sin(t)*v) for t in angles])
            for i in range(len(ring)-1):
                add([a+ring[i],b+ring[i],b+ring[i+1],a+ring[i+1]],ring[i]+ring[i+1],rgb)
        vertices=points[:-1] if np.linalg.norm(points[0]-points[-1])<1e-9 else points
        for center in vertices:
            for latitude in np.linspace(-np.pi/2,np.pi/2,7)[:-1]:
                high=latitude+np.pi/6
                for a,b in zip(angles,angles[1:]):
                    normals=[np.array([np.cos(t)*np.cos(p),np.sin(t)*np.cos(p),np.sin(p)])
                             for t,p in ((a,latitude),(b,latitude),(b,high),(a,high))]
                    add([center+radius*n for n in normals],sum(normals),rgb)
    ax.add_collection3d(Poly3DCollection(faces,facecolors=colors,edgecolors='none',zsort='average',clip_on=False))
