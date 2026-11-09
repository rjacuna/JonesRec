"""Mixed-color braid action without expanding projectors to TL matchings.

The state contains fusion labels, not individual cable connections. This
implements the disk F/R rules required by the relative evaluator; it does
not implement closure around the two handlebody punctures.
"""
from functools import lru_cache
from fusion_tangle import KL


@lru_cache(None)
def exchange_terms(x,a,b,y,i,j,sign):
    """Exact summands of a crossing, shared by evaluation and its trace."""
    return tuple((e,KL.recouple(x,a,i,b,y,e),KL.twist(a,b,e,sign),
                  KL.recouple(b,a,e,y,x,j))
                 for e in range(abs(a-b),a+b+1,2) if KL.admissible(x,e,y))


@lru_cache(None)
def exchange_block(x,a,b,y,sign):
    """((x a)_i b)_y -> ((x b)_j a)_y by F R F^-1."""
    out={}
    for i in range(abs(x-a),x+a+1,2):
        if not KL.admissible(i,b,y):continue
        for j in range(abs(x-b),x+b+1,2):
            if not KL.admissible(j,a,y):continue
            value=KL.R(0)
            for e,f,r,g in exchange_terms(x,a,b,y,i,j,sign):
                value+=f*r*g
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


def act(colors,vector,k,sign=1,observer=None):
    """Exchange boundary colors k and k+1 (one-based)."""
    colors=tuple(colors)
    if not 1<=k<len(colors) or sign not in (-1,1):raise ValueError('invalid crossing')
    a,b=colors[k-1:k+1];out={}
    if k==1:
        out={state:value*KL.twist(a,b,state[0],sign) for state,value in vector.items()}
        if observer is not None:
            for state,value in vector.items():
                observer(state,state,value,[('R',(a,b,state[0],sign),KL.twist(a,b,state[0],sign))])
    else:
        for state,value in vector.items():
            x=state[k-3] if k>=3 else colors[0];y=state[k-1];old=state[k-2]
            for (i,j),co in exchange_block(x,a,b,y,sign).items():
                if i!=old:continue
                target=state[:k-2]+(j,)+state[k-1:]
                out[target]=out.get(target,KL.R(0))+value*co
            if observer is not None:
                # Include cancelling and zero local summands as well as survivors.
                for j in range(abs(x-b),x+b+1,2):
                    if not KL.admissible(j,a,y):continue
                    target=state[:k-2]+(j,)+state[k-1:]
                    for e,f,r,g in exchange_terms(x,a,b,y,old,j,sign):
                        observer(state,target,value,[('F',(x,a,old,b,y,e),f),
                            ('R',(a,b,e,sign),r),('F',(b,a,e,y,x,j),g)])
    swapped=colors[:k-1]+(b,a)+colors[k+1:]
    return swapped,{state:value for state,value in out.items() if value}


def braid(colors,vector,word):
    for letter in word:colors,vector=act(colors,vector,abs(letter),1 if letter>0 else -1)
    return colors,vector


def cup(colors,vector,p,a,observer=None):
    """Insert the unnormalized a-colored cup after p boundary objects."""
    colors=tuple(colors);out={}
    if not 0<=p<=len(colors):raise ValueError('invalid cup position')
    for state,value in vector.items():
        if p==0:
            target=(0,colors[0])+state if colors else (0,)
            out[target]=out.get(target,KL.R(0))+value
            if observer is not None:observer(state,target,value,[('identity',(),KL.R(1))])
        else:
            x=state[p-2] if p>1 else colors[0]
            for i in range(abs(x-a),x+a+1,2):
                target=state[:p-1]+(i,x)+state[p-1:]
                coefficient=KL.recouple(a,a,0,x,x,i)
                out[target]=out.get(target,KL.R(0))+value*coefficient
                if observer is not None:observer(state,target,value,[('F',(a,a,0,x,x,i),coefficient)])
    return colors[:p]+(a,a)+colors[p:],{s:c for s,c in out.items() if c}


def cap(colors,vector,p,observer=None):
    """Contract boundary objects p,p+1 (zero-based) with the a-colored cap."""
    colors=tuple(colors);out={}
    if not 0<=p<len(colors)-1 or colors[p]!=colors[p+1]:raise ValueError('invalid cap')
    a=colors[p]
    for state,value in vector.items():
        if p==0:
            if state[0]!=0:
                if observer is not None:observer(state,None,value,[('cap rejects channel',(state[0],),KL.R(0))])
                continue
            target=state[2:] if len(colors)>2 else ()
            coefficient=KL.Delta(a)
        else:
            x=state[p-2] if p>1 else colors[0]
            i,y=state[p-1:p+1]
            if y!=x:
                if observer is not None:observer(state,None,value,[('cap requires equal labels',(x,y),KL.R(0))])
                continue
            target=state[:p-1]+state[p+1:]
            coefficient=KL.recouple(x,a,i,a,x,0)*KL.Delta(a)
        out[target]=out.get(target,KL.R(0))+value*coefficient
        if observer is not None:
            factors=([('F',(x,a,i,a,x,0),KL.recouple(x,a,i,a,x,0))] if p else [])
            observer(state,target,value,factors+[('Delta',(a,),KL.Delta(a))])
    return colors[:p]+colors[p+2:],{s:c for s,c in out.items() if c}
