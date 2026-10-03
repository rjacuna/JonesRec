"""Source-only residual chart at an actual color, without a target placeholder.

Exact finite-field rational identities retain all second-axis fluxes and faces.
The chart supplies genuine summed-source color/index calculations; it asserts
neither source independence nor a separately vanishing target quotient.
"""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import GF,PolynomialRing,load,save,matrix,vector
from certificate_811_local import OUT


class SourceChart:
    def __init__(self,first,n=2,prime=1000003,vvalue=4):
        self.n=n;self.F=GF(prime);self.v=self.F(vvalue);self.N=self.v**n;self.q=self.v**2
        self.P=PolynomialRing(self.F,'X3');self.K=self.P.fraction_field();self.Z=self.K(self.P.gen())
        self.R=PolynomialRing(self.K,'X2');self.Y=self.R.gen();self.L=self.R.fraction_field();self.dim=44
        self.p=1/(self.v**4*self.N**2);self.s=1/self.q;self.x0=self.q*self.N**2
        keep=list(range(40))+list(range(48,52))
        self.original_transports={d:T.matrix_from_rows_and_columns(keep,keep).apply_map(self.embed).change_ring(self.L)
                                  for d,T in first['reduced_transports'].items()}
        self.M=self.original_transports[1]
    def embed(self,f):
        def pol(p):
            out=self.R(0)
            for (a,b,c,d),co in p.dict().items():out+=self.F(co)*self.v**a*self.N**b*self.Y**c*self.Z**d
            return out
        return self.L(pol(f.numerator()))/pol(f.denominator())
    def at(self,f,x):
        den=f.denominator()(x)
        if not den:raise ArithmeticError('source-only original coefficient guard fails')
        return self.K(f.numerator()(x))/den
    def shift(self,f):return self.L(f.numerator()(self.q*self.Y))/f.denominator()(self.q*self.Y)
    def delta(self,b):return b.apply_map(self.shift)*self.M-b
    def infinity(self,f):
        if not f:return self.K(0)
        degree=f.numerator().degree()-f.denominator().degree()
        if degree>0:raise ArithmeticError('source-only connection grows at infinity')
        return self.K(0) if degree<0 else f.numerator().leading_coefficient()/f.denominator().leading_coefficient()
    def residue(self,f,x):
        if f.denominator()(x):return self.K(0)
        den,rem=f.denominator().quo_rem(self.Y-x)
        if rem or not den(x):raise ArithmeticError('source-only undeclared multiple pole')
        return self.K(f.numerator()(x))/den(x)
    def grouped(self,row):
        values=[]
        for f in row:
            polynomial,_=f.numerator().quo_rem(f.denominator())
            if polynomial.degree()>0:raise ArithmeticError('source-only residual grows at infinity')
            c0=self.K(polynomial[0]);cp=self.residue(f,self.p);c2=self.at(f*(self.Y-self.s)**2,self.s)
            c1=self.residue(f-self.L(c2)/(self.Y-self.s)**2,self.s)
            cs=[c0,cp,c1,c2]
            if f!=sum((self.L(c)*h for c,h in zip(cs,self.shapes)),self.L(0)):
                raise ArithmeticError(('source-only undeclared residual pole',str(f),str(f.denominator().factor())))
            values.append(cs)
        return vector(self.K,[cs[j] for j in range(4) for cs in values])
    def build(self):
        self.shapes=[self.L(1),self.L(1)/(self.Y-self.p),self.L(1)/(self.Y-self.s),self.L(1)/(self.Y-self.s)**2]
        charts=[('zero',self.M.apply_map(lambda f:self.at(f,0)).change_ring(self.K)/self.q-matrix.identity(self.K,44),self.L(1)/self.Y-1/self.x0),
                ('self',self.M.apply_map(lambda f:self.at(f,self.s/self.q)).change_ring(self.K),self.L(1)/(self.Y-self.s)-1/(self.x0-self.s)),
                ('linear',self.q*self.M.apply_map(self.infinity).change_ring(self.K)-matrix.identity(self.K,44),self.L(self.Y-self.x0))]
        coefficients=[];fluxes=[];self.kernel_dimensions={};self.image_data={}
        for name,A,shape in charts:
            basis=A.left_kernel().basis_matrix();self.kernel_dimensions[name]=basis.nrows()
            for b in basis.rows():
                flux=b.change_ring(self.L)*shape;fluxes.append(flux);coefficients.append(self.grouped(self.delta(flux)))
            rp=list(A.transpose().pivots());cp=list(A.pivots());inv=A.matrix_from_rows_and_columns(rp,cp).inverse()
            self.image_data[name]=(A,rp,cp,inv)
        self.H=matrix(self.K,coefficients);self.flux_generators=matrix(self.L,fluxes)
        self.rowpiv=list(self.H.transpose().pivots());independent=self.H.matrix_from_rows(self.rowpiv)
        self.colpiv=list(independent.pivots());pivot=independent.matrix_from_columns(self.colpiv);self.inverse=pivot.inverse()
        if self.inverse*pivot!=matrix.identity(self.K,len(self.rowpiv)) or pivot*self.inverse!=matrix.identity(self.K,len(self.rowpiv)):
            raise ArithmeticError('source-only exact two-sided pivot fails')
        if self.H!=self.H.matrix_from_columns(self.colpiv)*self.inverse*independent:raise ArithmeticError('source-only full generator coverage fails')
        self.keep=[i for i in range(176) if i not in self.colpiv]
        self.ambient=matrix(self.L,176,44)
        for j,h in enumerate(self.shapes):
            for i in range(44):self.ambient[44*j+i,i]=h
        self.B=self.ambient.matrix_from_rows(self.keep)
        self.projection=matrix(self.K,176,len(self.keep));self.corrections=matrix(self.L,176,44)
        for i in range(176):
            cs=vector(self.K,176);cs[i]=1;w=vector(self.K,[cs[j] for j in self.colpiv])*self.inverse;r=cs-w*independent
            self.projection[i,:]=vector(self.K,[r[j] for j in self.keep]);self.corrections[i,:]=w.change_ring(self.L)*self.flux_generators.matrix_from_rows(self.rowpiv)
        if self.ambient!=self.corrections.apply_map(self.shift)*self.M-self.corrections+self.projection.change_ring(self.L)*self.B:
            raise ArithmeticError('source-only all176 exact coefficient reconstruction fails')
        return self
    def image_solve(self,lead,A,rows,cols,inverse,kind):
        out=vector(self.K,44);weights=vector(self.K,[lead[j] for j in cols])*inverse
        for i,w in zip(rows,weights):out[i]=w
        if out*A!=lead:raise ArithmeticError('actual source law outside '+kind+' image')
        return out
    def reduce(self,original,moving_points=(),positive_points=()):
        t=vector(self.L,original);flux=vector(self.L,44)
        def pole(f,p):
            den=f.denominator();order=0
            while not den(p):
                den,rem=den.quo_rem(self.Y-p)
                if rem:raise ArithmeticError('actual source moving pole division fails')
                order+=1
            return order,self.K(f.numerator()(p))/den(p) if order else self.K(0)
        for p in moving_points:
            while any(not f.denominator()(p) for f in t):
                poles=[pole(f,p) for f in t];m=max(a for a,b in poles)
                if m>2:raise ArithmeticError('actual color negative pole exceeds retained budget2')
                lead=vector(self.K,[b if a==m else 0 for a,b in poles])
                A=self.M.apply_map(lambda f:self.at(f,p)).change_ring(self.K);rows=list(A.transpose().pivots());cols=list(A.pivots())
                inv=A.matrix_from_rows_and_columns(rows,cols).inverse()
                coeff=self.image_solve(self.q**m*lead,A,rows,cols,inv,'moving')
                piece=coeff.change_ring(self.L)*(self.L(1)/(self.Y-self.q*p)**m-1/(self.x0-self.q*p)**m)
                flux+=piece;t-=self.delta(piece)
                if max(a for a,b in map(lambda f:pole(f,p),t))>=m:raise ArithmeticError('actual negative moving pole was not reduced')
        for p in positive_points:
            while any(not f.denominator()(p) for f in t):
                poles=[pole(f,p) for f in t];m=max(a for a,b in poles)
                if m>2:raise ArithmeticError('actual color positive pole exceeds retained budget2')
                lead=vector(self.K,[b if a==m else 0 for a,b in poles])
                piece=(-lead).change_ring(self.L)*(self.L(1)/(self.Y-p)**m-1/(self.x0-p)**m)
                flux+=piece;t-=self.delta(piece)
                if max(a for a,b in map(lambda f:pole(f,p),t))>=m:raise ArithmeticError('actual positive moving pole was not reduced')
        degree=max([-1]+[int(f.numerator().degree()-f.denominator().degree()) for f in t if f])
        if degree>1:raise ArithmeticError('actual source law requires larger polynomial degree')
        if degree==1:
            lead=vector(self.K,[f.numerator().leading_coefficient()/f.denominator().leading_coefficient() if f and f.numerator().degree()-f.denominator().degree()==1 else 0 for f in t])
            piece=self.image_solve(lead,*self.image_data['linear'],'linear').change_ring(self.L)*(self.Y-self.x0)
            flux+=piece;t-=self.delta(piece)
        zero=vector(self.K,[self.residue(f,0) for f in t])
        if any(zero):
            piece=self.image_solve(zero,*self.image_data['zero'],'zero').change_ring(self.L)*(self.L(1)/self.Y-1/self.x0)
            flux+=piece;t-=self.delta(piece)
        cs=self.grouped(t);reduced=cs*self.projection;flux+=cs.change_ring(self.L)*self.corrections
        if original!=self.delta(flux)+reduced.change_ring(self.L)*self.B:raise ArithmeticError('actual original44 source-law rational replay fails')
        return reduced,flux
    def actual_states(self,original):
        def ev(f,k2,k3):
            coefficient=self.at(f,self.v**(2*k2));den=coefficient.denominator()(self.v**(2*k3))
            if not den:raise ArithmeticError('actual finite source chart lattice guard fails')
            return self.F(coefficient.numerator()(self.v**(2*k3)))/den
        states={}
        rows=[r for r in original['actual_source_states'] if r['n']==self.n]
        for k3 in range(self.n+1):
            total=vector(self.F,self.B.nrows())
            for r in rows:
                if r['k3']!=k3:continue
                ss=vector(self.F,list(r['state'][:40])+list(r['state'][52:56]))
                total+=self.B.apply_map(lambda f:ev(f,r['k2'],k3)).change_ring(self.F)*ss
            states[k3]=total
        return states
    def artifact(self):
        return dict(n=self.n,v=int(self.v),N=int(self.N),prime=int(self.F.characteristic()),connection=self.M,
                    original_transports=self.original_transports,retained_basis=self.B,ambient=self.ambient,
                    projection=self.projection,corrections=self.corrections,retained_indices=self.keep,
                    relation_matrix=self.H,flux_generators=self.flux_generators,kernel_dimensions=self.kernel_dimensions,
                    no_raw_target_placeholder=True)


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--n',type=int,default=3);args=ap.parse_args();start=time.perf_counter()
    first=load(str(OUT/'actual_integrated_affine56_constraint.sobj'));original=load(str(OUT/'actual_integrated_first_affine56.sobj'))
    chart=SourceChart(first,n=args.n).build();states=chart.actual_states(original)
    if args.n==2:
        old=load(str(OUT/'actual_integrated44_second_quotient_n2.sobj'))
        if old['projection']!=chart.projection or old['retained_physical44_basis']!=chart.B or old['quotient_flux_corrections']!=chart.corrections:
            raise ArithmeticError('source-only chart differs from retained original actualn2 chart')
    artifact=chart.artifact();artifact['actual_quotient_states']=states
    report=dict(status='actual_second_source_only_chart_replayed',n=args.n,v=int(chart.v),N=int(chart.N),prime=int(chart.F.characteristic()),ambient_classes=176,relation_rank=len(chart.rowpiv),quotient_dimension=chart.B.nrows(),kernel_dimensions=chart.kernel_dimensions,exact_original_coordinate_replays=176*44,actual_finite_source_states=len(states),no_raw_target_placeholder=True,characteristic_zero=False,ann_all_proved=False,seconds=time.perf_counter()-start)
    artifact['report']=report;stem='actual_integrated_second_source_chart_n'+str(args.n);save(artifact,str(OUT/(stem+'.sobj')));(OUT/(stem+'.json')).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)


if __name__=='__main__':main()
