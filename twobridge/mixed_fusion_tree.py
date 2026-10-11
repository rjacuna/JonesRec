"""Mixed-color braid action without expanding projectors to TL matchings.

The state contains fusion labels, not individual cable connections. This
implements the disk F/R rules required by the relative evaluator; it does
not implement closure around the two handlebody punctures.
"""
from functools import lru_cache
from fusion_tangle import KL


@lru_cache(None)
def exchange_block(x,a,b,y,sign):
    """((x a)_i b)_y -> ((x b)_j a)_y by F R F^-1."""
    out={}
    for i in range(abs(x-a),x+a+1,2):
        if not KL.admissible(i,b,y):continue
        for j in range(abs(x-b),x+b+1,2):
            if not KL.admissible(j,a,y):continue
            value=KL.R(0)
            for e in range(abs(a-b),a+b+1,2):
                if not KL.admissible(x,e,y):continue
                value+=KL.recouple(x,a,i,b,y,e)*KL.twist(a,b,e,sign)*KL.recouple(b,a,e,y,x,j)
            if value:out[i,j]=value
    return out


def trees(colors,total=None):
    colors=tuple(colors)
    if not colors:raise ValueError('at least one boundary color required')
    out=[()]
    for a in colors[1:]:
        out=[state+(c,) for state in out for c in
             range(abs((state[-1] if state else colors[0])-a),
                   (state[-1] if state else colors[0])+a+1,2)]
    return [state for state in out if total is None or
            (state[-1] if state else colors[0])==total]


def act(colors,vector,k,sign=1):
    """Exchange boundary colors k and k+1 (one-based)."""
    colors=tuple(colors)
    if not 1<=k<len(colors) or sign not in (-1,1):raise ValueError('invalid crossing')
    a,b=colors[k-1:k+1];out={}
    if k==1:
        out={state:value*KL.twist(a,b,state[0],sign) for state,value in vector.items()}
    else:
        for state,value in vector.items():
            x=state[k-3] if k>=3 else colors[0];y=state[k-1];old=state[k-2]
            for (i,j),co in exchange_block(x,a,b,y,sign).items():
                if i!=old:continue
                target=state[:k-2]+(j,)+state[k-1:]
                out[target]=out.get(target,KL.R(0))+value*co
    swapped=colors[:k-1]+(b,a)+colors[k+1:]
    return swapped,{state:value for state,value in out.items() if value}


def braid(colors,vector,word):
    for letter in word:colors,vector=act(colors,vector,abs(letter),1 if letter>0 else -1)
    return colors,vector


def cup(colors,vector,p,a):
    """Insert the unnormalized a-colored cup after p boundary objects."""
    colors=tuple(colors);out={}
    if not 0<=p<=len(colors):raise ValueError('invalid cup position')
    for state,value in vector.items():
        if p==0:
            target=(0,colors[0])+state if colors else (0,)
            out[target]=out.get(target,KL.R(0))+value
        else:
            x=state[p-2] if p>1 else colors[0]
            for i in range(abs(x-a),x+a+1,2):
                target=state[:p-1]+(i,x)+state[p-1:]
                coefficient=KL.recouple(a,a,0,x,x,i)
                out[target]=out.get(target,KL.R(0))+value*coefficient
    return colors[:p]+(a,a)+colors[p:],{s:c for s,c in out.items() if c}


def cap(colors,vector,p):
    """Contract boundary objects p,p+1 (zero-based) with the a-colored cap."""
    colors=tuple(colors);out={}
    if not 0<=p<len(colors)-1 or colors[p]!=colors[p+1]:raise ValueError('invalid cap')
    a=colors[p]
    for state,value in vector.items():
        if p==0:
            if state[0]!=0:continue
            target=state[2:] if len(colors)>2 else ()
            coefficient=KL.Delta(a)
        else:
            x=state[p-2] if p>1 else colors[0]
            i,y=state[p-1:p+1]
            if y!=x:continue
            target=state[:p-1]+state[p+1:]
            coefficient=KL.recouple(x,a,i,a,x,0)*KL.Delta(a)
        out[target]=out.get(target,KL.R(0))+value*coefficient
    return colors[:p]+colors[p+2:],{s:c for s,c in out.items() if c}
