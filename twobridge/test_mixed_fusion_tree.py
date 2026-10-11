"""Mixed F/R rules checked against independent explicit TL morphisms."""
from mixed_fusion_tree import KL,trees,act,braid,cup,cap
from relative_fusion import vertex,dagger,compose,tensor,identity,jw


def tree(a,b,c,i,y):
    return compose(y,i+c,a+b+c,tensor(i,a+b,c,c,vertex(a,b,i),identity(c)),vertex(i,c,y))


def crossing(a,b,sign):
    out={}
    for e in range(abs(a-b),a+b+1,2):
        v=compose(a+b,e,a+b,vertex(b,a,e),dagger(e,a+b,vertex(a,b,e)))
        for match,co in v.items():out[match]=out.get(match,KL.R(0))+co*KL.twist(a,b,e,sign)*KL.Delta(e)/KL.theta(a,b,e)
    return {m:c for m,c in out.items() if c}


def check():
    checked=0
    for a,b,c in ((1,1,2),(1,2,1),(2,1,2),(1,1,3)):
        for y in range((a+b+c)%2,a+b+c+1,2):
            for state in trees((a,b,c),y):
                i=state[0]
                for sign in (-1,1):
                    colors,result=act((a,b,c),{state:KL.R(1)},2,sign)
                    B=tensor(a,a,b+c,b+c,identity(a),crossing(b,c,sign))
                    lhs=compose(y,a+b+c,a+b+c,B,tree(a,b,c,i,y))
                    rhs={}
                    for (j,_),coef in result.items():
                        for matching,value in tree(a,c,b,j,y).items():rhs[matching]=rhs.get(matching,KL.R(0))+coef*value
                    rhs={m:value for m,value in rhs.items() if value}
                    assert lhs==rhs,(a,b,c,y,i,sign)
                    back_colors,back=act(colors,result,2,-sign)
                    assert back_colors==(a,b,c) and back=={state:KL.R(1)}
                    checked+=1
    for colors in ((1,2,1),(2,1,2),(1,1,3)):
        for state in trees(colors):
            seed={state:KL.R(1)}
            assert braid(colors,seed,[1,2,1])==braid(colors,seed,[2,1,2])
    # A large core remains one integer label. No JW or TL routines are called
    # by act; its state count is controlled by admissibility channels.
    color=(1,6,1);seed={trees(color,6)[0]:KL.R(1)}
    _,result=braid(color,seed,[2,1,2,-1,-2,-1])
    assert result==seed
    for x in range(1,4):
        for a in range(1,4):
            colors,v=cup((x,),{():KL.R(1)},1,a)
            lhs=tensor(x,x,0,2*a,jw(x),vertex(a,a,0))
            rhs={}
            for (i,_),co in v.items():
                for match,value in tree(x,a,a,i,x).items():rhs[match]=rhs.get(match,KL.R(0))+co*value
            assert lhs=={m:c for m,c in rhs.items() if c},(x,a)
            cc,vv=cap(colors,v,1)
            assert cc==(x,) and vv=={():KL.Delta(a)}
    for p in range(4):
        colors=(1,2,1);state=trees(colors,2)[0];seed={state:KL.R(1)}
        cc,v=cup(colors,seed,p,2);cc,v=cap(cc,v,p)
        assert cc==colors and v=={state:KL.Delta(2)}
    print('PASS',checked,'exact mixed-color TL comparisons, inverse crossings, braid relations; color-six compressed action',flush=True)


if __name__=='__main__':check()
