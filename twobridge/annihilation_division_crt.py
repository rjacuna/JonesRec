"""Known-right-divisor Ore division using symbolic primes and CRT/Wang.

The exact polynomial product (INCLUDING the reconstructed remainder) is
mandatory. A modular zero remainder is never accepted as divisibility.
"""
from parallel_backend import ordered_map, width
from sage.all import GF,PolynomialRing,previous_prime,lcm
from skein_store import digest
from ore_crt_division import encode,decode,pack,unpack,lift_fraction,decode_qq,divide,shift


def profile(images):
    """Projective denominator profiles; retain ALL cohorts, including first."""
    return tuple(max((i+j,-j,i,j) for i,j,v in image[1] if v) for image in images)


def compatible_cohorts(items):
    groups={}
    for key,images in items:
        groups.setdefault(profile(images),[]).append(key)
    return sorted(groups.values(),key=lambda group:(-len(group),tuple(map(str,group))))


def map_fraction(c,F):
    def convert(poly):return F.ring()({mon:F.base_ring()(a) for mon,a in poly.dict().items()})
    den=convert(c.denominator())
    if not den:raise ValueError('exceptional prime denominator')
    return F(convert(c.numerator()))/den


def exact_product_with_remainder(P,A,R,remainder):
    """Clear denominators coefficientwise; avoid rational running sums."""
    B=P[0].parent().ring()
    def check(k):
        terms=[R[i]*shift(A[k-i],i) for i in range(len(R)) if 0<=k-i<len(A) and R[i] and A[k-i]]
        if k<len(remainder):terms.append(remainder[k])
        if k<len(P):terms.append(-P[k])
        if not terms:return True
        den=lcm([c.denominator() for c in terms])
        if sum((B(c*den) for c in terms),B(0)):return False
        return True
    return all(ordered_map('exact-checks',check,range(max(len(P),len(R)+len(A)-1,len(remainder)))))


def reconstruct_division(P,A,store,task):
    if not P or not A or not A[-1]:raise ValueError('invalid Ore dividend or divisor')
    spec={'schema':'known-divisor-symbolic-CRT-v3','P':list(map(str,P)),'A':list(map(str,A))}
    division_task=digest({'parent':task,'input':spec});store.put(division_task,'input',0,spec)
    old=store.get(division_task,'checked_result',0)
    if old is not None:return list(map(P[0].parent(),old['quotient'])),list(map(P[0].parent(),old['remainder']))
    prime=536870909;items=[];K=P[0].parent()
    def image_worker(prime):
        image_task=digest({'division':division_task,'prime':int(prime)})
        store.put(image_task,'input',0,{'division':division_task,'prime':int(prime)})
        data=store.get(image_task,'result',0)
        if data is None:
            try:
                F=PolynomialRing(GF(prime),names=K.variable_names()).fraction_field()
                dividend=[map_fraction(c,F) for c in P];divisor=[map_fraction(c,F) for c in A]
                if not divisor[-1]:raise ValueError('exceptional prime leading coefficient')
                def load():
                    slots=store.slots(image_task,'division_step')
                    return store.get(image_task,'division_step',min(map(int,slots))) if slots else None
                Q,rem=divide(dividend,divisor,load=load,
                             save=lambda i,c:store.put(image_task,'division_step',i,c))
                data={'prime':int(prime),'quotient_length':len(Q),'remainder_length':len(rem),
                      'images':list(map(encode,Q+rem))}
                store.put(image_task,'result',0,data)
            except (ValueError,ZeroDivisionError) as error:
                store.put(image_task,'rejected',0,{'reason':str(error)})
                return None
        return image_task,data
    while True:
        batch=[]
        for _ in range(width('primes')):
            batch.append(prime);prime=int(previous_prime(prime))
        for image in ordered_map('primes',image_worker,batch,key=division_task):
            if image is not None:
                image_task,data=image
                items.append((image_task,data['images']))
        for cohort in compatible_cohorts(items):
            inputs=[store.get(t,'result',0) for t in cohort];primes=[c['prime'] for c in inputs]
            attempt=digest({'division':division_task,'cohort':cohort})
            if store.get(attempt,'failed_exact',0) is not None:continue
            def lift(i):
                candidate=store.get(attempt,'candidate',i)
                if candidate is None:
                    candidate=lift_fraction([c['images'][i] for c in inputs],primes)
                    if candidate is not None:store.put(attempt,'candidate',i,candidate)
                return candidate
            candidates=ordered_map('reconstruction',lift,range(len(inputs[0]['images'])),key=attempt)
            if any(c is None for c in candidates):continue
            values=[decode_qq(c,K) for c in candidates]
            cut=inputs[0]['quotient_length'];Q,rem=values[:cut],values[cut:]
            if not exact_product_with_remainder(P,A,Q,rem):
                store.put(attempt,'failed_exact',0,{'exact_identity':False});continue
            result={'quotient':list(map(str,Q)),'remainder':list(map(str,rem)),
                    'exact_polynomial_identity':True}
            evidence={'prime_tasks':cohort,'attempt':attempt,'result_sha256':digest(result)}
            store.put(division_task,'division_evidence',digest(evidence),evidence)
            store.put(division_task,'checked_result',0,result)
            print('CRT DIVISION verified',len(Q)-1,'quotient order,',len(cohort),'prime images',flush=True)
            return Q,rem
