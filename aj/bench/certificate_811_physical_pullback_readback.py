"""Independent pure-Python arithmetic and finite-source replay of e0 leaves.

No Sage, transition matrix, producer import, source-zero premise, or claimed
generic recurrence enters this reader.  Its own rational polynomial arithmetic
checks both local row identities and the explicit face decomposition, then its
own channel sums rebuild the old/new actual1319 source vectors.
"""
import argparse
import hashlib
import json
from functools import lru_cache
from pathlib import Path

ROOT=Path(__file__).resolve().parents[2]
OUT=ROOT/'out/holonomic_source/parallel_811'
P=1000003


def trim(a):
    a=[x%P for x in a]
    while a and not a[-1]:a.pop()
    return tuple(a)


def padd(a,b):return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def pneg(a):return trim([-x for x in a])
def pmul(a,b):
    if not a or not b:return ()
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]=(out[i+j]+x*y)%P
    return trim(out)
def pdiv(a,b):
    if not b:raise ValueError('zero polynomial divisor')
    rem=list(a);q=[0]*max(0,len(a)-len(b)+1);inv=pow(b[-1],-1,P)
    while len(rem)>=len(b):
        k=len(rem)-len(b);c=rem[-1]*inv%P;q[k]=c
        for j,x in enumerate(b):rem[k+j]=(rem[k+j]-c*x)%P
        rem=list(trim(rem))
    return trim(q),trim(rem)
def pgcd(a,b):
    while b:a,b=b,pdiv(a,b)[1]
    return trim([x*pow(a[-1],-1,P) for x in a]) if a else ()
def peval(a,x):
    r=0
    for c in reversed(a):r=(r*x+c)%P
    return r


class Fraction:
    def __init__(self,n=(),d=(1,)):
        n=trim(n);d=trim(d)
        if not d:raise ValueError('zero rational denominator')
        if not n:self.n=();self.d=(1,);return
        g=pgcd(n,d);n,rn=pdiv(n,g);d,rd=pdiv(d,g)
        if rn or rd:raise ValueError('independent rational cancellation is inexact')
        u=pow(d[-1],-1,P);self.n=trim([x*u for x in n]);self.d=trim([x*u for x in d])
    def __add__(self,b):return Fraction(padd(pmul(self.n,b.d),pmul(b.n,self.d)),pmul(self.d,b.d))
    def __neg__(self):return Fraction(pneg(self.n),self.d)
    def __sub__(self,b):return self+(-b)
    def __mul__(self,b):return Fraction(pmul(self.n,b.n),pmul(self.d,b.d))
    def __eq__(self,b):return self.n==b.n and self.d==b.d
    def __bool__(self):return bool(self.n)
    def at(self,x):
        den=peval(self.d,x)
        if not den:raise ValueError('independent canceled coefficient point guard fails')
        return peval(self.n,x)*pow(den,-1,P)%P
    def shift(self,q):return Fraction([c*pow(q,i,P) for i,c in enumerate(self.n)],
                                      [c*pow(q,i,P) for i,c in enumerate(self.d)])


ZERO=Fraction();ONE=Fraction((1,))
def scalar(a):return Fraction((a,))
def rowadd(a,b):return [x+y for x,y in zip(a,b)]
def rowsub(a,b):return [x-y for x,y in zip(a,b)]
def rowmul(a,M):
    out=[ZERO]*M['columns']
    for i,j,x in M['entries']:
        if a[i]:out[j]=out[j]+a[i]*x
    return out
def rowat(a,x):return [f.at(x) for f in a]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%P
def intmul(a,M,x):return rowat(rowmul([scalar(t) for t in a],M),x)
def matvalue(M,x,vec):
    out=[0]*M['rows']
    for i,j,f in M['entries']:out[i]=(out[i]+f.at(x)*vec[j])%P
    return out
def same(a,b,why):
    if a!=b:raise ValueError(why)


def replay(data):
    report=data['report'];field=data['field'];n=report['n'];v=field['v'];q=field['q'];e=field['old_endpoint'];x0=field['future_endpoint']
    same((report['prime'],v,q),(P,4,16),'fiber field/order differs')
    same(field['N'],pow(v,n,P),'actual color variable differs')
    same(e,pow(v,2*n,P),'actual terminal differs');same(x0,q*e%P,'actual future differs')
    catalog=[]
    for raw in data['literal_fraction_catalog']:
        for kind in ['numerator','denominator']:
            a=raw[kind]
            if any(type(c) is not int or not 0<=c<P for c in a) or (a and not a[-1]):
                raise ValueError('noncanonical finite integer polynomial')
        catalog.append(Fraction(raw['numerator'],raw['denominator']))
    def vector_record(raw):
        out=[ZERO]*raw['dimension'];seen=set()
        for j,index in raw['entries']:
            if j in seen or not 0<=j<len(out) or not catalog[index]:raise ValueError('invalid sparse row pointer')
            seen.add(j);out[j]=catalog[index]
        return out
    V={name:vector_record(raw) for name,raw in data['vectors'].items()}
    M={name:dict(rows=raw['rows'],columns=raw['columns'],entries=[[i,j,catalog[k]] for i,j,k in raw['entries']])
       for name,raw in data['matrices'].items()}
    S={name:[catalog[i] for i in ids] for name,ids in data['shape_fraction_ids'].items()}
    def original_poly(terms):
        out=()
        for ex,a,b in terms:
            if len(ex)!=3 or any(type(x) is not int or x<0 for x in ex):
                raise ValueError('original third polynomial variable order differs')
            c=int(a)*pow(int(b),-1,P)*pow(v,ex[0],P)*pow(field['N'],ex[1],P)%P
            monomial=[0]*ex[2]+[c];out=padd(out,monomial)
        return out
    original=[Fraction(original_poly(r['numerator']),original_poly(r['denominator']))
              for r in data['original_third_fraction_catalog3']]
    original_color=[ZERO]*174
    for j,index in data['original_physical_color_row174']:original_color[j]=original[index]
    same(V['new_third_integrand174'],original_color,'original generic physical color coefficient specialization differs')
    originalM={(i,j):original[index] for i,j,index in data['original_selected_third_index_entries']}
    same({(i,j):x for i,j,x in M['third_index174']['entries']},originalM,
         'original generic selected third coefficient specialization differs')
    def weighted_main(c,new=False):
        shape=S['third_new' if new else 'third_old'];tag='next_' if new else 'old_'
        out=[ZERO]*174
        for bank,j in enumerate([0,1,2,3,4,6]):
            out=rowadd(out,[a*shape[j] for a in c[174*bank:174*(bank+1)]])
        out=rowadd(out,[a*shape[5] for a in rowmul(c[1044:1056],M[tag+'frame12x174'])])
        out=rowadd(out,[a*shape[7] for a in rowmul(c[1056:1068],M[tag+'future12x174'])])
        return out
    def weighted_born(c,new=False):
        shape=S['born_new' if new else 'born_old'];out=[ZERO]*11
        for j,h in enumerate(shape):out=rowadd(out,[a*h for a in c[11*j:11*(j+1)]])
        return out
    nextflux=[a.shift(q) for a in V['third_flux174']]
    transported=rowmul(nextflux,M['third_index174'])
    same(V['new_third_integrand174'],rowadd(rowsub(transported,V['third_flux174']),weighted_main(V['old_main_moment1068'])),
         'independent185-coordinate third rational identity fails')
    same(rowat(V['third_flux174'],x0),[0]*174,'third future-normalized flux differs')
    same(V['third_lower174'],[scalar(-x) for x in rowat(V['third_flux174'],1)],'actual third lower sign differs')
    same(V['third_contracted_upper174'],[scalar(x) for x in rowat(transported,e)],'contracted-before-evaluation third upper differs')
    same(V['genuine_created_endpoint174'],[scalar(x) for x in rowat(V['new_weighted174'],x0)],'genuine created third term differs')
    created=V['genuine_created_endpoint174'];upper=V['third_contracted_upper174']
    same(V['created_born_box11'],rowmul(rowmul(created[:130],M['next_selected_basis130x44']),M['next_endpoint44x11']),
         'true next-color created born box differs')
    same(V['created_born_box_color11'],rowmul(V['created_born_box11'],M['born_color11']),'selected original born color multiplication differs')
    same(V['old_contracted_upper_born_box11'],rowmul(rowmul(upper[:130],M['selected_basis130x44']),M['endpoint44x11']),
         'true old contracted upper born box differs')
    bornsum=rowadd(rowadd(V['created_born_box_color11'],V['old_contracted_upper_born_box11']),rowmul(V['new_born_weight11'],M['born_color11']))
    same(V['combined_old_born_box11'],bornsum,'combined genuine old born box differs')
    btransport=rowmul([a.shift(q) for a in V['born_flux11']],M['born_index11'])
    same(bornsum,rowadd(rowsub(btransport,V['born_flux11']),weighted_born(V['old_born_moment55'])),
         'independent born11 rational coefficient identity fails')
    same(rowat(V['born_flux11'],x0),[0]*11,'born future-normalized coefficient differs')
    same(V['born_lower_primitive11'],[scalar(-x) for x in rowat(V['born_flux11'],1)],'born actual lower sign differs')
    same(V['born_contracted_upper11'],[scalar(x) for x in rowat(btransport,e)],'born contracted old top differs')
    born_top=[scalar(x) for x in rowat(V['created_born_box11'],x0)]
    born_top=rowadd(born_top,[scalar(x) for x in rowat(rowmul(created[162:],M['next_terminal_endpoint12x11']),x0)])
    same(V['true_new_born_top11'],born_top,'genuine new born top readout differs')
    same(V['created_diagonal_terminal11'],rowmul(born_top,M['born_diagonal11']),'genuine diagonal top multiplication differs')
    oldlo=[scalar(x) for x in rowat(rowmul(upper[130:162],M['lower_endpoint32x11']),1)]
    same(V['old_contracted_upper_lower11'],oldlo,'actual lower32 endpoint matching differs')
    oldup=[scalar(x) for x in rowat(rowmul(upper[162:],M['terminal_endpoint12x11']),e)]
    same(V['old_contracted_upper_terminal11'],oldup,'actual terminal12 endpoint matching differs')
    # The e0 seed has no separate lower/born input rows.  Keep their explicit
    # zero vectors, rather than deleting fields from the general face recipe.
    for name in ['new_born_weight11','new_born_diagonal_terminal11','created_lower_born11','direct_lower174']:
        if any(V[name]):raise ValueError('physical e0 seed acquired an unrelated input block')
    same(V['total_born_lower11'],rowadd(oldlo,V['born_lower_primitive11']),'total true born lower assembly differs')
    same(V['total_born_terminal11'],rowadd(rowadd(V['created_diagonal_terminal11'],oldup),V['born_contracted_upper11']),
         'total true born terminal assembly differs')
    outgoing=rowat(V['old_main_moment1068']+V['third_lower174']+V['old_born_moment55']+
                   V['total_born_lower11']+V['total_born_terminal11'],1)
    same(outgoing,data['outgoing1319'],'literal final selected outgoing row differs')
    incoming=[0]*1319;incoming[0]=1;same(data['incoming1319'],incoming,'selected source is not the physical e0 seed')

    @lru_cache(None)
    def qi(k):return (pow(v,k,P)-pow(v,-k,P))*pow(v-pow(v,-1,P),-1,P)%P
    @lru_cache(None)
    def fac(k):
        out=1
        for j in range(1,k+1):out=out*qi(j)%P
        return out
    def term(alpha,j,ks):
        if j<max(ks,default=0):return 0
        out=pow(-1,j if alpha%2 else 0,P)*pow(v,alpha*j*(j+1),P)*qi(2*j+1)%P
        for k in ks:out=out*fac(j+k)*pow(fac(j-k),-1,P)%P
        return out
    @lru_cache(None)
    def ch(alpha,m,ks):return sum(term(alpha,j,ks) for j in range(max(ks),m+1))%P
    def top(alpha,m,ks):return term(alpha,m+1,ks)
    def h(m,k):return pow(-1,k,P)*fac(m-k)*pow(fac(k)**2*fac(m+k+1),-1,P)%P
    def scale(m):return pow(v,-2*m*(m+2),P)*pow(qi(m+1),-1,P)%P
    def U(m):return pow(-1,m+1,P)*fac(2*m+2)*pow(fac(m+1)**2,-1,P)%P
    def first_shape(m,kind,k):
        x=pow(v,2*k,P)
        return 1 if kind==0 else pow(x-pow(v,-2*m-4,P),-1,P) if kind==1 else pow(x-pow(v,-2,P),-1,P)
    incident=data['incident_source_recipe']
    @lru_cache(None)
    def first(m,k2,k3):
        pref=scale(m)*h(m,k2)*h(m,k3)%P;rows=[]
        middle=[ch(2,m,(k2,k3)),top(2,m,(k2,k3))];tail=[ch(-3,m,(k3,)),top(-3,m,(k3,))]
        for a,b,kind in incident:
            volume=sum(h(m,k)*first_shape(m,kind,k)*(top(2,m,(k,)) if a else ch(2,m,(k,)))*
                       (top(-1,m,(k,k2)) if b else ch(-1,m,(k,k2))) for k in range(m+1))%P
            rows += [pref*volume*middle[c]*tail[d]%P for c in range(2) for d in range(2)]
        child=pref*U(m)*top(2,m,())*top(-1,m,(k2,))%P
        return tuple(rows+[child*middle[c]*tail[d]%P for c in range(2) for d in range(2)])
    def born(m,k2):
        pref=scale(m)*U(m)*h(m,k2)*top(2,m,(k2,))*top(-3,m,())%P;rows=[]
        for a,b,kind in incident:
            volume=sum(h(m,k)*first_shape(m,kind,k)*(top(2,m,(k,)) if a else ch(2,m,(k,)))*
                       (top(-1,m,(k,k2)) if b else ch(-1,m,(k,k2))) for k in range(m+1))%P
            rows.append(pref*volume%P)
        return rows+[pref*U(m)*top(2,m,())*top(-1,m,(k2,))%P]
    def actual(new=False):
        m=n+int(new);tag='next_' if new else 'old_';basis=M['next_selected_basis130x44' if new else 'selected_basis130x44']
        states=[]
        for k3 in range(m+1):
            moment=[0]*130
            for k2 in range(m+1):
                point=matvalue(basis,pow(v,2*k2,P),first(m,k2,k3));moment=[(a+b)%P for a,b in zip(moment,point)]
            states.append(moment+[first(m,0,k3)[i] for i in data['lower_source44_selectors']]+
                          [first(m,m,k3)[i] for i in data['terminal_source44_selectors']])
        bs=[born(m,k) for k in range(m+1)];shapes=S['third_new' if new else 'third_old'];bshapes=S['born_new' if new else 'born_old'];out=[]
        for j in [0,1,2,3,4,6]:out += [sum(shapes[j].at(pow(v,2*k,P))*ss[i] for k,ss in enumerate(states))%P for i in range(174)]
        for name,j in [('frame12x174',5),('future12x174',7)]:
            values=[matvalue(M[tag+name],1,ss) for ss in states]
            out += [sum(shapes[j].at(pow(v,2*k,P))*ss[i] for k,ss in enumerate(values))%P for i in range(12)]
        out+=states[0]
        for shape in bshapes:out += [sum(shape.at(pow(v,2*k,P))*ss[i] for k,ss in enumerate(bs))%P for i in range(11)]
        return out+bs[0]+bs[-1],states,bs
    old,old174,oldborn=actual();new,new174,newborn=actual(True);sources=data['finite_sources']
    for key,value in [('actual_old_source1319',old),('actual_new_source1319',new),
                      ('actual_old_coupled174',old174),('actual_new_coupled174',new174),
                      ('actual_old_born11',oldborn),('actual_new_born11',newborn)]:
        same(value,sources[key],'independent direct finite source differs: '+key)
    left=dot(outgoing,old);right=new[0]
    same(left,right,'actual selected finite functional values differ')
    same(left,report['actual_old_functional_value'],'reported old finite value differs')
    for k,ss in enumerate(old174):same(dot(rowat(V['new_third_integrand174'],pow(v,2*k,P)),ss),new174[k][0],
                                      'actual selected coupled color point fails')
    for k in range(n):
        same(dot(rowat(nextflux,pow(v,2*k,P)),old174[k+1]),dot(rowat(transported,pow(v,2*k,P)),old174[k]),
             'independent actual selected third primitive interior fails')
    for k,ss in enumerate(oldborn):same(dot(rowat(V['created_born_box_color11'],pow(v,2*k,P)),ss),
        dot(rowat(V['created_born_box11'],pow(v,2*k,P)),newborn[k]),'actual selected born color point fails')
    same(dot(rowat(V['true_new_born_top11'],1),newborn[-1]),
         dot(rowat(V['created_diagonal_terminal11'],1),oldborn[-1]),'genuine born diagonal endpoint fails')
    thirdsum=sum(dot(rowat(V['new_third_integrand174'],pow(v,2*k,P)),ss) for k,ss in enumerate(old174))%P
    thirdreduced=dot(rowat(V['old_main_moment1068'],1),old[:1068]);thirdlo=dot(rowat(V['third_lower174'],1),old174[0]);thirdup=dot(rowat(V['third_contracted_upper174'],1),old174[-1])
    bornsumvalue=sum(dot(rowat(V['combined_old_born_box11'],pow(v,2*k,P)),ss) for k,ss in enumerate(oldborn))%P
    bornreduced=dot(rowat(V['old_born_moment55'],1),old[1242:1297]);bornlo=dot(rowat(V['born_lower_primitive11'],1),oldborn[0]);bornup=dot(rowat(V['born_contracted_upper11'],1),oldborn[-1])
    same(thirdsum,(thirdreduced+thirdlo+thirdup)%P,'actual third finite telescope fails')
    same(bornsumvalue,(bornreduced+bornlo+bornup)%P,'actual born finite telescope fails')
    createdvalue=dot(rowat(V['genuine_created_endpoint174'],1),new174[-1])
    same(createdvalue,sum(dot(rowat(V['created_born_box11'],pow(v,2*k,P)),ss) for k,ss in enumerate(newborn))%P,
         'actual true third creation endpoint bridge fails')
    ledger=dict(old_third_integrand_sum=thirdsum,old_third_reduced_moments=thirdreduced,
        genuine_third_lower=thirdlo,genuine_third_contracted_upper=thirdup,true_new_third_created=createdvalue,
        combined_old_born_integrand_sum=bornsumvalue,old_born_reduced_moments=bornreduced,
        genuine_born_lower=bornlo,genuine_born_contracted_upper=bornup,
        true_new_born_diagonal_top=dot(rowat(V['true_new_born_top11'],1),newborn[-1]),
        actual_old_outgoing=left,actual_new_physical=right)
    same(ledger,data['actual_finite_source_ledger'],'independent actual complete face ledger differs')
    return dict(n=n,next_n=n+1,independent_rational_coordinate_identities=185,
        independent_actual_source_coordinates=2638,independent_actual_finite_functional_value=left,
        sparse_selected_outgoing_nonzero=sum(bool(a) for a in outgoing),literal_fraction_count=len(catalog),
        independent_channel_sums_true_children_and_all_faces_replayed=True,
        characteristic_zero=False,actual_generic_selected_kernel_binding_complete=False,ann_all_proved=False)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,choices=[2,3],required=True);args=ap.parse_args()
    path=OUT/('actual_physical_e0_pullback_n'+str(args.n)+'.json');raw=path.read_bytes();data=json.loads(raw)
    for pin in data['report']['original_source_fingerprints']+data['report']['selector_sources']:
        source=Path(pin['path']);same(hashlib.sha256(source.read_bytes()).hexdigest(),pin['sha256'],'immutable selected original pin changed')
    result=dict(schema='actual.physical.e0.selected.pullback.independent.python.readback.v1',
        source=dict(path=str(path),sha256=hashlib.sha256(raw).hexdigest(),bytes=len(raw)),**replay(data))
    destination=path.with_name(path.stem+'_independent_readback.json')
    if destination.exists():same(json.loads(destination.read_text()),result,'preserve completed selected independent readback')
    else:destination.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__=='__main__':main()
