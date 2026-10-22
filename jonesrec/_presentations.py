"""Native Sage drawings, keeping the Jones closure pairings explicit."""


def plot(data, **options):
    from sage.all import BraidGroup, Link, arc, line
    if data['kind']=='standard':
        # Spherogram labels start at zero; Sage PD labels start at one.
        return Link([[x+1 for x in row] for row in data['pd']]).plot(**options)
    word=data['word']; count=data['strands']
    color=options.pop('color','#223b5b')
    braid=BraidGroup(count)(word);height=len(braid.Tietze())
    result=braid.plot(color=color,orientation='bottom-top',**options)
    if not height:
        height=1
        for i in range(count): result+=line([(i,0),(i,height)],color=color)
    # The evaluator's bottom and top pairings are one-based. Nested pairs
    # get nested semicircles, and adjacent pairs give the ordinary 4-plat.
    from sage.all import pi
    for key,y,start,end in [('bottom',0,pi,2*pi),('top',height,0,pi)]:
        for a,b in data[key]:
            a,b=sorted((a-1,b-1)); radius=(b-a)/2
            result+=arc(((a+b)/2,y),radius,sector=(start,end),color=color)
    result.axes(False)
    result.set_aspect_ratio(1)
    return result
