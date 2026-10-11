"""Check pivotal transposes of every local cup, cap, and mixed-color braid."""
from sage.all import matrix,diagonal_matrix
from six_three_modular_moments import specialize_rules
from mixed_fusion_tree import trees
from fusion_bilinear import norm,step

field,A=specialize_rules(1000003,2);norm.cache_clear()
for colors in ((1,1),(2,2),(1,2,1),(2,1,2,1)):
    for total in range(sum(colors)+1):
        states=trees(colors,total)
        if not states:continue
        events=[['cup',p] for p in range(len(colors)+1)]+[['crossing',p,sgn] for p in range(1,len(colors)) for sgn in (-1,1)]
        for event in events:
            target,_=step(colors,{states[0]:field(1)},event);outputs=trees(target,total)
            forward=matrix(field,len(outputs),len(states))
            backward=matrix(field,len(states),len(outputs))
            for j,state in enumerate(states):
                boundary,image=step(colors,{state:field(1)},event);assert boundary==target
                for key,value in image.items():forward[outputs.index(key),j]=value
            for j,state in enumerate(outputs):
                boundary,image=step(target,{state:field(1)},event,reverse=True);assert boundary==tuple(colors)
                for key,value in image.items():backward[states.index(key),j]=value
            gi=diagonal_matrix(field,[norm(tuple(colors),s) for s in states]);go=diagonal_matrix(field,[norm(target,s) for s in outputs])
            assert forward.transpose()*go==gi*backward,(colors,total,event)
print('PASS fusion norms give the exact pivotal transpose for mixed-color crossings and cups/caps')
