"""Single-functional pullback through the genuine augmented color chart.

Specialize the immutable original source coefficients, reduce one174 row
and its genuinely coupled born3 forcing, and retain all five source blocks.
No residual recurrence or annihilation premise is used. The n2 check binds
the resulting row to the independently assembled actual1319 transition.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


class OriginalData:
    def __init__(self):
        self.paths=[OUT/'actual_integrated_third_source_char0.sobj',OUT/'actual_integrated_third_color_char0.sobj',
            OUT/'actual_integrated_second_source_char0_chart.sobj',OUT/'actual_integrated_third_endpoint_bridge.sobj',
            OUT/'actual_integrated_birth_strata.sobj',OUT/'actual_integrated_final_color_moment_full_zero_future_n2.sobj']
        source,color,chart,self.endpoint,births,full=[load(str(p)) for p in self.paths]
        self.M=source['coupled_third_transport174'];self.C=color['coupled_color_transport174'];self.B=chart['retained_physical44_basis']
        self.born=next(s for s in births['strata'] if set(s['born_axes'])=={2})
        self.frame_rows=full['frame_residue_rows'];self.future_rows=full['future_pole_source_rows']
        self.fingerprints=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for p in self.paths]


class BornFiber:
    def __init__(self,owner):
        self.o=owner;self.F=F=owner.F;self.q=q=owner.q;self.e=e=owner.e;self.x0=owner.x0;self.p=p=owner.p;self.s=s=owner.s
        self.P=PolynomialRing(F,'Y');self.K=K=self.P.fraction_field();self.Y=Y=K(self.P.gen());v=owner.v;N=owner.N
        def original(f,NN):
            def poly(a):
                if any(x or z or y%2 for (_,_,x,y,z) in a.dict()):raise ArithmeticError('born3 original coefficient has a born/odd index')
                return sum((K(F(c)*v**a*NN**b)*Y**(y//2) for (a,b,x,y,z),c in a.dict().items()),K(0))
            return poly(f.numerator())/poly(f.denominator())
        born=owner.data.born
        self.M=born['readout_transports'][1].apply_map(lambda f:original(f,N)).change_ring(K)
        self.C=born['readout_transports'][3].apply_map(lambda f:original(f,N)).change_ring(K)
        Mnext=born['readout_transports'][1].apply_map(lambda f:original(f,v*N)).change_ring(K)
        self.C0=self.C.apply_map(lambda f:self.at(f,F(1))).change_ring(F)
        self.D=Mnext.apply_map(lambda f:self.at(f,e)).change_ring(F)*self.C.apply_map(lambda f:self.at(f,e)).change_ring(F)
        self.Mi=self.M.apply_map(self.infinity).change_ring(F);self.infinity_inverse={}
        self.shapes=[K(1),Y,K(1)/(Y-p),K(1)/(Y-s),K(1)/(Y-s)**2]
        self.next_shapes=[K(1),Y,K(1)/(Y-p/q),K(1)/(Y-s),K(1)/(Y-s)**2]
        double=self.C.apply_map(lambda f:self.at(f*(Y-q*self.x0)**2,q*self.x0)).change_ring(F)
        simple=matrix(F,11,11,[self.at((f-K(c)/(Y-q*self.x0)**2)*(Y-q*self.x0),q*self.x0) for f,c in zip(self.C.list(),double.list())])
        Mp=self.M.apply_map(lambda f:self.at(f,self.x0)).change_ring(F);Md=self.M.apply_map(lambda f:self.at(f.derivative(),self.x0)).change_ring(F)
        if any((double*Mp).list()) or any((simple*Mp/q+double*Md/q**2).list()):raise ArithmeticError('original born3 future image is not the exact zero chart')
    def at(self,f,y):
        den=f.denominator()(y)
        if not den:raise ArithmeticError('original born3 pullback coefficient guard fails')
        return self.F(f.numerator()(y))/den
    def shift(self,f):return self.K(f.numerator()(self.q*self.Y))/f.denominator()(self.q*self.Y)
    def delta(self,b):return self.o.row_combine(self.o.row_multiply(b.apply_map(self.shift),self.M),b,subtract=True)
    def infinity(self,f):
        a,b=f.numerator(),f.denominator()
        if a.degree()>b.degree():raise ArithmeticError('original born3 index has positive infinity degree')
        return self.F(a.leading_coefficient()/b.leading_coefficient()) if a.degree()==b.degree() else self.F(0)
    def reduce(self,row):
        F,K,Y,q=self.F,self.K,self.Y,self.q;remaining=vector(K,row);flux=vector(K,11)
        negative=self.p/q
        while any(not f.denominator()(negative) for f in remaining):
            parts=[self.o.pole(f,negative) for f in remaining];order=max(a for a,b in parts)
            if order>2:raise ArithmeticError('born3 pullback negative order exceeds2')
            lead=vector(F,[b if a==order else 0 for a,b in parts]);A=self.M.apply_map(lambda f:self.at(f,negative)).change_ring(F)
            weights=self.o.image(A,q**order*lead);piece=weights.change_ring(K)*(K(1)/(Y-self.p)**order-1/(self.x0-self.p)**order)
            flux=self.o.row_combine(flux,piece);remaining=self.o.row_combine(remaining,self.delta(piece),subtract=True)
        for positive in [x for x in [q*self.p,q*self.x0] if x not in [self.p,self.s,self.x0,F(0)]]:
            while any(not f.denominator()(positive) for f in remaining):
                parts=[self.o.pole(f,positive) for f in remaining];order=max(a for a,b in parts)
                if order>3:raise ArithmeticError('born3 pullback positive order exceeds3')
                weights=-vector(F,[b if a==order else 0 for a,b in parts]);piece=weights.change_ring(K)*(K(1)/(Y-positive)**order-1/(self.x0-positive)**order)
                flux=self.o.row_combine(flux,piece);remaining=self.o.row_combine(remaining,self.delta(piece),subtract=True)
        while True:
            polys=[f.numerator().quo_rem(f.denominator())[0] for f in remaining];order=max(a.degree() for a in polys)
            if order<=1:break
            if order>3:raise ArithmeticError('born3 pullback polynomial order exceeds3')
            target=vector(F,[a[order] for a in polys])
            solver=getattr(self.o,'born_infinity_solver',None)
            trace=getattr(self.o,'stage_trace',None)
            if trace is not None:trace('born_infinity_solve_begin',order=order)
            if solver is not None:
                # Solve only the required row, with an independent exact
                # substitution. Do not materialize an unused full inverse.
                A=q**order*self.Mi-matrix.identity(F,11)
                weights=solver(target,A)
            else:
                if order not in self.infinity_inverse:
                    A=q**order*self.Mi-matrix.identity(F,11)
                    if A.rank()!=11:raise ArithmeticError('born3 pullback infinity resonance needs a genuine additional moment')
                    self.infinity_inverse[order]=A.inverse()
                weights=self.o.row_multiply(target,self.infinity_inverse[order])
            if trace is not None:trace('born_infinity_solve_complete',order=order)
            piece=weights.change_ring(K)*(Y**order-self.x0**order);flux=self.o.row_combine(flux,piece);remaining=self.o.row_combine(remaining,self.delta(piece),subtract=True)
        grouped=[]
        for f in remaining:
            a,_=f.numerator().quo_rem(f.denominator());two=self.at(f*(Y-self.s)**2,self.s)
            cs=[F(a[0]),F(a[1]),self.at(f*(Y-self.p),self.p),self.at((f-K(two)/(Y-self.s)**2)*(Y-self.s),self.s),two]
            if f!=sum((K(c)*h for c,h in zip(cs,self.shapes)),K(0)):raise ArithmeticError('born3 pullback outside the original55 chart')
            grouped.append(cs)
        coeff=vector(F,[cs[j] for j in range(5) for cs in grouped])
        reconstruct=vector(K,[sum((K(coeff[11*j+i])*h for j,h in enumerate(self.shapes)),K(0)) for i in range(11)])
        if not self.o.row_equal(row,self.o.row_combine(self.delta(flux),reconstruct)):raise ArithmeticError('original born3 pullback row identity fails')
        if any(self.at(f,self.x0) for f in flux):raise ArithmeticError('born3 pullback loses future normalization')
        lower=-flux.apply_map(lambda f:self.at(f,F(1))).change_ring(F)
        upper=self.o.row_multiply(flux.apply_map(self.shift),self.M).apply_map(lambda f:self.at(f,self.e)).change_ring(F)
        return coeff,flux,lower,upper


class ActualFiber:
    def __init__(self,data,n,*,coefficient_field=None,parameter_v=4,parameter_N=None):
        self.data=data;self.n=n;self.F=F=GF(1000003) if coefficient_field is None else coefficient_field
        self.v=v=F(parameter_v);self.N=N=v**n if parameter_N is None else F(parameter_N);self.q=q=v**2
        self.e=e=N**2;self.x0=q*e;self.p=p=1/(v**4*e);self.s=s=1/q;self.u=u=F(1)/2
        self.P=PolynomialRing(F,'Z');self.K=K=self.P.fraction_field();self.Z=Z=K(self.P.gen());self.zero_inverse={}
        def original(f,NN):
            def poly(a):return self.P({int(z):sum((F(c)*v**i*NN**j for (i,j,k),c in a.dict().items() if k==z),F(0)) for z in {e[2] for e in a.dict()}})
            return K(poly(f.numerator()))/poly(f.denominator())
        self.M=data.M.apply_map(lambda f:original(f,N)).change_ring(K);self.C=data.C.apply_map(lambda f:original(f,N)).change_ring(K)
        Cnext=data.C.apply_map(lambda f:original(f,v*N)).change_ring(K);Mnext=data.M.apply_map(lambda f:original(f,v*N)).change_ring(K)
        self.C0=self.C.apply_map(lambda f:self.at(f,F(1))).change_ring(F)
        def residue(A):return A.apply_map(lambda f:self.at(f*(Z-u),u)).change_ring(F)
        old_res=residue(self.C);new_res=residue(Cnext)
        self.frame_old=old_res.matrix_from_rows(data.frame_rows);self.frame_new=new_res.matrix_from_rows(data.frame_rows)
        self.frame_cols=list(self.frame_old.pivots());self.frame_inverse=self.frame_old.matrix_from_columns(self.frame_cols).inverse()
        if old_res!=old_res.matrix_from_columns(self.frame_cols)*self.frame_inverse*self.frame_old:raise ArithmeticError('original frame image coverage changed at this fiber')
        new_cols=list(self.frame_new.pivots())
        if len(new_cols)!=12 or new_res!=new_res.matrix_from_columns(new_cols)*self.frame_new.matrix_from_columns(new_cols).inverse()*self.frame_new:raise ArithmeticError('next original frame image coverage changed')
        if any((self.frame_new*old_res).list()):raise ArithmeticError('original frame pole staircase is not zero')
        def future(A,B,point):
            two=A.apply_map(lambda f:self.at(f*(Z-q*point)**2,q*point)).change_ring(F)
            one=matrix(F,174,174,[self.at((f-K(c)/(Z-q*point)**2)*(Z-q*point),q*point) for f,c in zip(A.list(),two.list())])
            Mp=B.apply_map(lambda f:self.at(f,point)).change_ring(F);Md=B.apply_map(lambda f:self.at(f.derivative(),point)).change_ring(F)
            if any((two*Mp).list()):raise ArithmeticError('original future double principal product is not zero')
            return one*Mp/q+two*Md/q**2,two
        old_future,old_two=future(self.C,self.M,self.x0);new_future,_=future(Cnext,Mnext,q*self.x0)
        self.future_old=old_future.matrix_from_rows(data.future_rows);self.future_new=new_future.matrix_from_rows(data.future_rows)
        self.future_cols=list(self.future_old.pivots());self.future_inverse=self.future_old.matrix_from_columns(self.future_cols).inverse()
        if old_future!=old_future.matrix_from_columns(self.future_cols)*self.future_inverse*self.future_old:raise ArithmeticError('original future image coverage changed')
        new_cols=list(self.future_new.pivots())
        if len(new_cols)!=12 or new_future!=new_future.matrix_from_columns(new_cols)*self.future_new.matrix_from_columns(new_cols).inverse()*self.future_new:raise ArithmeticError('next future image coverage changed')
        if any((self.future_new*old_two).list()) or any((self.future_new*old_future).list()):raise ArithmeticError('original future pole staircase is not zero')
        self.shapes=[K(1),K(1)/(Z-p),K(1)/(Z-s),K(1)/(Z-s)**2,K(1)/(Z-u),K(1)/(Z-u)**2,K(1)/Z,K(1)/(Z-self.x0)]
        self.next_shapes=[K(1),K(1)/(Z-p/q),K(1)/(Z-s),K(1)/(Z-s)**2,K(1)/(Z-u),K(1)/(Z-u)**2,K(1)/Z,K(1)/(Z-q*self.x0)]
        self.born=b=BornFiber(self);Y=b.Y;KY=b.K
        def endpoint(f,NN):
            def poly(a):
                if any(any(e[3:]) for e in a.dict()):raise ArithmeticError('original endpoint retains a born third index')
                return sum((KY(F(c)*v**i*NN**j)*Y**y for (i,j,y,*tail),c in a.dict().items()),KY(0))
            return poly(f.numerator())/poly(f.denominator())
        self.E=data.endpoint['endpoint44_to_born3_source11'].apply_map(lambda f:endpoint(f,N)).change_ring(KY)
        self.Enext=data.endpoint['endpoint44_to_born3_source11'].apply_map(lambda f:endpoint(f,v*N)).change_ring(KY)
        self.El=data.endpoint['endpoint_lower32_to_born3_lower11'].apply_map(lambda f:endpoint(f,N)).change_ring(KY)
        self.Elnext=data.endpoint['endpoint_lower32_to_born3_lower11'].apply_map(lambda f:endpoint(f,v*N)).change_ring(KY)
        self.Eu=data.endpoint['endpoint_terminal12_to_born3_terminal11'].apply_map(lambda f:endpoint(f,N)).change_ring(KY)
        self.Eunext=data.endpoint['endpoint_terminal12_to_born3_terminal11'].apply_map(lambda f:endpoint(f,v*N)).change_ring(KY)
        def basis(f,NN):
            def scalar(c):
                def poly(a):
                    if any(z for (_,_,z) in a.dict()):raise ArithmeticError('selected original source moment retains a third-index coefficient')
                    return sum((F(c)*v**i*NN**j for (i,j,z),c in a.dict().items()),F(0))
                return poly(c.numerator())/poly(c.denominator())
            def poly(a):return b.P([scalar(c) for c in a.list()])
            return KY(poly(f.numerator()))/poly(f.denominator())
        self.B=data.B.apply_map(lambda f:basis(f,N)).change_ring(KY);self.Bnext=data.B.apply_map(lambda f:basis(f,v*N)).change_ring(KY)
    def at(self,f,z):
        den=f.denominator()(z)
        if not den:raise ArithmeticError('original augmented pullback coefficient guard fails')
        return self.F(f.numerator()(z))/den
    def shift(self,f):return self.K(f.numerator()(self.q*self.Z))/f.denominator()(self.q*self.Z)
    def row_multiply(self,row,M):
        action=getattr(self,'row_multipliers',{}).get(row.base_ring())
        return row*M if action is None else action(row,M)
    def row_combine(self,left,right,subtract=False):
        action=getattr(self,'row_multipliers',{}).get(left.base_ring())
        if action is not None:return action.combine(left,right,subtract=subtract)
        return left-right if subtract else left+right
    def row_equal(self,left,right):
        action=getattr(self,'row_multipliers',{}).get(left.base_ring())
        return left==right if action is None else action.equal(left,right)
    def delta(self,b):return self.row_combine(self.row_multiply(b.apply_map(self.shift),self.M),b,subtract=True)
    def pole(self,f,z):
        den=f.denominator();order=0;x=den.parent().gen()
        while not den(z):
            den,rem=den.quo_rem(x-z)
            if rem:raise ArithmeticError('original pole division is inexact')
            order+=1
        return order,self.F(f.numerator()(z))/den(z) if order else self.F(0)
    def image(self,A,lead):
        rows=list(A.transpose().pivots());cols=list(A.pivots());out=vector(self.F,A.nrows())
        weights=self.row_multiply(vector(self.F,[lead[j] for j in cols]),A.matrix_from_rows_and_columns(rows,cols).inverse())
        for i,w in zip(rows,weights):out[i]=w
        if not self.row_equal(self.row_multiply(out,A),lead):raise ArithmeticError('augmented source residue is outside the original source image')
        return out
    def weighted(self,coeff,new=False):
        K=self.K;shapes=self.next_shapes if new else self.shapes
        frame=self.frame_new if new else self.frame_old;future=self.future_new if new else self.future_old
        row=vector(K,174)
        for j in range(5):row+=coeff[j*174:(j+1)*174].change_ring(K)*shapes[j]
        row+=coeff[870:1044].change_ring(K)*shapes[6]
        row+=(coeff[1044:1056]*frame).change_ring(K)*shapes[5]
        row+=(coeff[1056:1068]*future).change_ring(K)*shapes[7]
        return row
    def reduce(self,row):
        F,K,Z,q=self.F,self.K,self.Z,self.q;remaining=vector(K,row);flux=vector(K,174)
        negative=self.p/q
        while any(not f.denominator()(negative) for f in remaining):
            parts=[self.pole(f,negative) for f in remaining];order=max(a for a,b in parts)
            if order>2:raise ArithmeticError('augmented pullback negative order exceeds2')
            A=self.M.apply_map(lambda f:self.at(f,negative)).change_ring(F);lead=vector(F,[b if a==order else 0 for a,b in parts])
            weights=self.image(A,q**order*lead);piece=weights.change_ring(K)*(K(1)/(Z-self.p)**order-1/(self.x0-self.p)**order)
            flux=self.row_combine(flux,piece);remaining=self.row_combine(remaining,self.delta(piece),subtract=True)
        positive=q*self.x0
        while any(not f.denominator()(positive) for f in remaining):
            parts=[self.pole(f,positive) for f in remaining];order=max(a for a,b in parts)
            if order>2:raise ArithmeticError('augmented pullback positive order exceeds2')
            weights=-vector(F,[b if a==order else 0 for a,b in parts]);piece=weights.change_ring(K)*(K(1)/(Z-positive)**order-1/(self.x0-positive)**order)
            flux=self.row_combine(flux,piece);remaining=self.row_combine(remaining,self.delta(piece),subtract=True)
        while max(a for a,b in [self.pole(f,F(0)) for f in remaining])>1:
            parts=[self.pole(f,F(0)) for f in remaining];order=max(a for a,b in parts)
            if order>3:raise ArithmeticError('augmented pullback zero order exceeds3')
            if order not in self.zero_inverse:
                A=self.M.apply_map(lambda f:self.at(f,F(0))).change_ring(F)/q**order-matrix.identity(F,174)
                if A.rank()!=174:raise ArithmeticError('higher zero pullback has an unretained resonance')
                self.zero_inverse[order]=A.inverse()
            weights=self.row_multiply(vector(F,[b if a==order else 0 for a,b in parts]),self.zero_inverse[order])
            piece=weights.change_ring(K)*(K(1)/Z**order-1/self.x0**order);flux=self.row_combine(flux,piece);remaining=self.row_combine(remaining,self.delta(piece),subtract=True)
        grouped=[]
        for f in remaining:
            a,_=f.numerator().quo_rem(f.denominator())
            if a.degree()>0:raise ArithmeticError('augmented pullback has an unretained polynomial moment')
            two=self.at(f*(Z-self.s)**2,self.s);frame2=self.at(f*(Z-self.u)**2,self.u)
            cs=[F(a[0]),self.at(f*(Z-self.p),self.p),self.at((f-K(two)/(Z-self.s)**2)*(Z-self.s),self.s),two,
                self.at((f-K(frame2)/(Z-self.u)**2)*(Z-self.u),self.u),frame2,self.at(f*Z,F(0)),self.at(f*(Z-self.x0),self.x0)]
            if f!=sum((K(c)*h for c,h in zip(cs,self.shapes)),K(0)):raise ArithmeticError('augmented pullback outside the original eight-shape chart')
            grouped.append(cs)
        raw=vector(F,[cs[j] for j in range(8) for cs in grouped]);fw=self.row_multiply(vector(F,[raw[5*174+i] for i in self.frame_cols]),self.frame_inverse)
        tw=self.row_multiply(vector(F,[raw[7*174+i] for i in self.future_cols]),self.future_inverse)
        if not self.row_equal(self.row_multiply(fw,self.frame_old),raw[5*174:6*174]) or not self.row_equal(self.row_multiply(tw,self.future_old),raw[7*174:8*174]):raise ArithmeticError('augmented pullback outside the retained frame/future source images')
        coeff=vector(F,list(raw[:870])+list(raw[6*174:7*174])+list(fw)+list(tw))
        if not self.row_equal(row,self.row_combine(self.delta(flux),self.weighted(coeff))):raise ArithmeticError('original augmented pullback row coefficient identity fails')
        if any(self.at(f,self.x0) for f in flux):raise ArithmeticError('augmented pullback loses original future normalization')
        lower=-flux.apply_map(lambda f:self.at(f,F(1))).change_ring(F)
        upper=self.row_multiply(flux.apply_map(self.shift),self.M).apply_map(lambda f:self.at(f,self.e)).change_ring(F)
        return coeff,flux,lower,upper
    def pullback(self,incoming):
        weighted=self.weighted(incoming[:1068],new=True)
        literal=self.row_multiply(weighted,self.C)
        checkpoint=getattr(self,'color_action_checkpoint',None)
        if checkpoint is not None:
            checkpoint(dict(incoming=incoming,weighted=weighted,literal=literal))
        return self.pullback_from_color(incoming=incoming,weighted=weighted,literal=literal)
    def pullback_from_color(self,*,incoming,weighted,literal):
        coeff,flux,lower,upper=self.reduce(literal)
        state=dict(incoming=incoming,weighted=weighted,literal=literal,
            coeff=coeff,flux=flux,lower=lower,upper=upper)
        checkpoint=getattr(self,'third_reduction_checkpoint',None)
        if checkpoint is not None:checkpoint(state)
        return self.pullback_from_reduced(**state)
    def pullback_from_reduced(self,*,incoming,weighted,literal,coeff,flux,lower,upper):
        F,K=self.F,self.K;b=self.born;KY=b.K;e=self.e
        created=weighted.apply_map(lambda f:self.at(f,self.q*e)).change_ring(F)
        created_box=self.row_multiply(self.row_multiply(created[:130].change_ring(KY),self.Bnext),self.Enext)
        old_box=self.row_combine(self.row_multiply(created_box,b.C),self.row_multiply(self.row_multiply(upper[:130].change_ring(KY),self.B),self.E))
        old_lower=self.row_multiply(self.row_multiply(created[130:162],self.Elnext.apply_map(lambda f:b.at(f,F(1))).change_ring(F)),b.C0)
        old_lower=self.row_combine(old_lower,self.row_multiply(upper[130:162],self.El.apply_map(lambda f:b.at(f,F(1))).change_ring(F)))
        born_top=created_box.apply_map(lambda f:b.at(f,self.q*e)).change_ring(F)
        born_top=self.row_combine(born_top,self.row_multiply(created[162:],self.Eunext.apply_map(lambda f:b.at(f,self.q*e)).change_ring(F)))
        old_terminal=self.row_combine(self.row_multiply(born_top,b.D),self.row_multiply(upper[162:],self.Eu.apply_map(lambda f:b.at(f,e)).change_ring(F)))
        new_born_weight=vector(KY,11)
        for j,h in enumerate(b.next_shapes):new_born_weight+=incoming[1242+11*j:1242+11*(j+1)].change_ring(KY)*h
        old_box=self.row_combine(old_box,self.row_multiply(new_born_weight,b.C))
        old_terminal=self.row_combine(old_terminal,self.row_multiply(new_born_weight.apply_map(lambda f:b.at(f,self.q*e)).change_ring(F),b.D))
        state=dict(incoming=incoming,coeff=coeff,lower=lower,literal=literal,
            flux=flux,old_box=old_box,old_lower=old_lower,old_terminal=old_terminal)
        checkpoint=getattr(self,'pullback_checkpoint',None)
        if checkpoint is not None:checkpoint(state)
        return self.finish_pullback(**state)
    def finish_pullback(self,*,incoming,coeff,lower,literal,flux,old_box,old_lower,old_terminal):
        """Finish the born reduction from an exactly saved third-source stage."""
        F=self.F;b=self.born
        trace=getattr(self,'stage_trace',None)
        if trace is not None:trace('born_reduce_begin')
        birth_coeff,birth_flux,birth_lower,birth_upper=b.reduce(old_box)
        if trace is not None:trace('born_reduce_complete')
        old_lower=self.row_combine(self.row_combine(old_lower,birth_lower),self.row_multiply(incoming[1297:1308],b.C0))
        old_terminal=self.row_combine(self.row_combine(old_terminal,birth_upper),self.row_multiply(incoming[1308:],b.D))
        lower=self.row_combine(lower,self.row_multiply(incoming[1068:1242],self.C0))
        outgoing=vector(F,list(coeff)+list(lower)+list(birth_coeff)+list(old_lower)+list(old_terminal))
        return outgoing,dict(original_new_third_row174=literal,original_third_flux174=flux,
            original_combined_old_born3_box11=old_box,original_born3_flux11=birth_flux,
            source_blocks=[1068,174,55,11,11],characteristic_zero=(F.characteristic()==0),ann_all_proved=False)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=2)
    ap.add_argument('--check-n2',action='store_true');ap.add_argument('--input',help='saved incoming1319 vector at new color')
    ap.add_argument('--raw-target',action='store_true',help='one bounded Horner step of the immutable14-offset source action')
    ap.add_argument('--resume',action='store_true');ap.add_argument('--steps',type=int,default=1)
    args=ap.parse_args();start=time.perf_counter()
    if args.n<0:raise ValueError('natural base color required')
    if not 1<=args.steps<=3:raise ValueError('at most three single-functional color steps per shared-lane child')
    if args.resume and not args.raw_target:raise ValueError('resume applies only to immutable raw-target Horner checkpoints')
    if args.raw_target:
        raw_horner(args,start);return
    data=OriginalData();fiber=ActualFiber(data,args.n);F=fiber.F
    if args.input:incoming=load(args.input)['incoming1319']
    else:incoming=vector(F,[F((i+17)*(i+31)) for i in range(1319)])
    outgoing,recipe=fiber.pullback(incoming)
    if args.check_n2:
        if args.n!=2:raise ValueError('actual independent matrix check is n2 only')
        independent=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))
        if outgoing!=incoming*independent['color1319']:raise ArithmeticError('single-row pullback differs from complete original1319 matrix')
        if outgoing.dot_product(independent['actual_old1319'])!=incoming.dot_product(independent['actual_new1319']):raise ArithmeticError('single-row actual finite source transition fails')
    report=dict(status='original_augmented_single_functional_pullback_replayed',n=args.n,next_n=args.n+1,v=4,prime=1000003,
        dimension=1319,input_nonzero=sum(bool(a) for a in incoming),output_nonzero=sum(bool(a) for a in outgoing),
        original_third_and_born3_row_coordinate_identities=185,actual_n2_full_matrix_row_check=args.check_n2,
        original_source_artifacts=data.fingerprints,all_five_source_blocks_and_endpoints_retained=True,
        characteristic_zero=False,generic_source_or_annihilation_premise=False,stable_raw_target_submodule_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    stem='actual_integrated_augmented_pullback_n'+str(args.n);p=OUT/(stem+'.sobj');tmp=OUT/(stem+'_writing.sobj')
    payload=dict(incoming1319=incoming,outgoing1319=outgoing,recipe=recipe,report=report);save(payload,str(tmp))
    if load(str(tmp))!=payload:raise ArithmeticError('single-row pullback literal save/load readback fails')
    tmp.replace(p);report.update(atomic_literal_readback=True,artifact=dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size))
    (OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='original_source_artifacts'}),flush=True)


def raw_horner(args,start):
    F=GF(1000003);prime=1000003;vf=4;base=args.n;stem='actual_integrated_raw_target_horner_n'+str(base)
    manifestpath=OUT/(stem+'_latest.json');rawpath=ROOT/'out/qholo/8_11_ahat.json'
    rawsha=hashlib.sha256(rawpath.read_bytes()).hexdigest()
    if rawsha!='519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41':raise ArithmeticError('fixed raw operator changed')
    if args.resume:
        manifest=json.loads(manifestpath.read_text());p=Path(manifest['artifact']['path'])
        if hashlib.sha256(p.read_bytes()).hexdigest()!=manifest['artifact']['sha256']:raise ArithmeticError('raw-target atomic Horner checkpoint changed')
        previous=load(str(p));incoming=previous['row1319'];weights=previous['raw_weights14'];current=previous['current_color']
        if previous['base_color']!=base or previous['raw_operator_sha256']!=rawsha:raise ArithmeticError('raw-target Horner source origin changed')
    else:
        if manifestpath.exists():raise ValueError('existing raw-target checkpoints must be preserved with --resume')
        raw=json.loads(rawpath.read_text())['coefficients']
        if len(raw)!=457100 or max(r[0] for r in raw)!=13:raise ArithmeticError('fixed raw operator size/order changed')
        vals=[0]*14;vp={};np={};NN=pow(vf,base,prime)
        for d,j,e,c in raw:
            if e not in vp:vp[e]=pow(vf,-2*e,prime)
            if j not in np:np[j]=pow(NN,-2*j,prime)
            vals[d]=(vals[d]+c*vp[e]*np[j])%prime
        weights=vector(F,vals);current=base+13;incoming=vector(F,1319);incoming[0]=weights[13]
        del raw,vp,np
    if current==base:
        print(json.dumps(dict(status='fixed_raw_source_action_horner_already_complete',base_n=base,artifact=manifest['artifact'],ann_all_proved=False)),flush=True);return
    data=OriginalData()
    if args.resume and previous['original_source_artifacts']!=data.fingerprints:raise ArithmeticError('original source coefficient fingerprints changed')
    stop=max(base,current-args.steps)
    while current>stop:
        n=current-1;fiber=ActualFiber(data,n);outgoing,recipe=fiber.pullback(incoming)
        if n==2:
            independent=load(str(OUT/'actual_integrated_augmented_color1319_n2.sobj'))
            if outgoing!=incoming*independent['color1319']:raise ArithmeticError('raw-target single-row step differs from actual1319 matrix')
        outgoing[0]+=weights[n-base];current=n
        report=dict(status='fixed_raw_source_action_horner_reduced' if current==base else 'fixed_raw_source_action_horner_atomic_checkpoint',
            base_n=base,current_color=current,remaining_color_steps=current-base,
            raw_integer_rows=457100,raw_operator_sha256=rawsha,raw_offset_order=13,
            row_nonzero=sum(bool(a) for a in outgoing),source_blocks=[1068,174,55,11,11],
            all_original_row_identities_and_faces_retained=True,source_defined_initial_values_still_required=True,
            characteristic_zero=False,stable_target_submodule_checked=False,ann_all_proved=False,seconds=time.perf_counter()-start)
        if current==base and base==2:
            report['actual_augmented_n2_target_contraction']=int(outgoing.dot_product(independent['actual_old1319']))
            if report['actual_augmented_n2_target_contraction']:raise ArithmeticError('fixed raw Horner action fails actual n2 source')
        p=OUT/(stem+'_at_'+str(current)+'.sobj');tmp=OUT/(stem+'_writing.sobj')
        if p.exists():raise ValueError('immutable raw-target Horner color checkpoint already exists')
        payload=dict(base_color=base,current_color=current,row1319=outgoing,raw_weights14=weights,
            raw_operator_sha256=rawsha,original_source_artifacts=data.fingerprints,last_step_recipe=recipe,report=report)
        save(payload,str(tmp))
        if load(str(tmp))!=payload:raise ArithmeticError('atomic raw-target Horner literal save/load readback fails')
        tmp.replace(p);report.update(atomic_literal_readback=True,artifact=dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size))
        mtmp=OUT/(stem+'_latest_writing.json');mtmp.write_text(json.dumps(report,indent=2)+'\n');mtmp.replace(manifestpath)
        incoming=outgoing;del fiber
        print(json.dumps(report),flush=True)


if __name__=='__main__':main()
