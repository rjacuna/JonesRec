"""Enhanced GK orchestration. Exact identities and explicit open results only."""
from .algebra import (ordinary,trim,classical,encode_op,decode_op,adjoint,decode,divide,
                      sigma,verify_universal,dual_right_factor)
from .sequence import Sequence,regular_from
from .factors import direct_class,adjoint_class,cyclic_lift
from .casoratian import build
from .storage import digest,manifest


def run(P,anchors,annihilation,binding,worker,store=None,max_degree=None,progress=None,provided=None):
    if not (annihilation.get('verified') or annihilation.get('assumed')):raise ValueError('independent annihilation replay or explicit hypothesis is required')
    from .algebra import F,q,encode
    def anchor_wire(a):return encode(F(a.numerator()(q))/F(a.denominator()(q)))
    anchored=[[int(n),anchor_wire(a)] for n,a in sorted(anchors.items())]
    binding=dict(binding,anchor_sha256=digest(anchored))
    sources=manifest();P,v=ordinary(P)
    certified_start=annihilation.get('valid_from',0)
    if type(certified_start) is not int or certified_start<0:raise ValueError('invalid certified annihilation start')
    valid_from=max(certified_start+v,*[regular_from(a,certified_start+v) for a in P if a]);stages=[];reconstructions=[]
    task=digest({'schema':'minimality-v1','input':binding,'source':sources,'backend':worker.identity})
    if store:store.put(task,'input',0,{'binding':binding,'source':sources,'backend':worker.identity})
    def search(A,mode='all'):
        key=digest({'operator':encode_op(A),'backend':worker.identity,'mode':mode})
        value=store.get(task,'qhyper',key) if store else None
        if value is None:
            value=worker.search(A,mode)
            if store:
                # Failed attempts are events, not permanent empty factor bindings.
                if value.get('status') in ('complete','partial'):store.put(task,'qhyper',key,value)
                else:store.event(task,'qhyper_open',key=key,result=value)
        return value
    while True:
        seq=Sequence(P,anchors,valid_from);nonzero=seq.nonzero();slice=classical(P)
        stage={'operator':encode_op(P),'valid_from':valid_from,'nonzero':nonzero,'classical':slice,
               'jobs':[],'orders':{},'reduction':None}
        stages.append(stage)
        if progress:progress({'stage':'classical','order':len(P)-1,'admissible_orders':slice['admissible_orders']})
        if slice['irreducible'] or len(P)==2:
            status='minimal';stage['conclusion']='classical_irreducibility' if len(P)>2 else 'order_one_nonzero_germ';break
        r=len(P)-1;reduced=None
        for k,orientation in [(1,'direct'),(r-1,'adjoint')]:
            if k not in slice['admissible_orders'] or stage['orders'].get(str(k),{}).get('excluded'):continue
            if orientation=='adjoint':
                first=search(adjoint(P),'one');first_checks=[]
                shortcut={'orientation':'adjoint-one','operator':encode_op(adjoint(P)),'qhyper':first,'classes':first_checks}
                stage['jobs'].append(shortcut)
                for cls in first.get('classes',[]):
                    check,candidate=adjoint_class(P,cls,seq);first_checks.append(check)
                    if candidate is not None:
                        reduced=candidate;stage['reduction']=check;break
                    from .algebra import left_cofactor,monic
                    b=decode(cls['basis'][0]);base=decode(cls['base_ratio'])
                    _,B=left_cofactor(P,base*sigma(b)/b);B=monic(B)
                    Bslice=classical(B);check['cofactor_classical']=Bslice;check['cofactor']=encode_op(B)
                    for m in slice['admissible_orders']:
                        if m<2:continue
                        known_no_one=(m==2 and stage['orders'].get('1',{}).get('no_first_order_right_factor'))
                        classical_no_factor=Bslice['horizontal'] and (Bslice['irreducible'] or m-1 not in Bslice['admissible_orders'])
                        if known_no_one or classical_no_factor:
                            stage['orders'][str(m)]={'excluded':True,'route':'nonzero-cofactor',
                               'cofactor':encode_op(B),'cofactor_classical':Bslice,
                               'proof':'order-m annihilation forces an order-(m-1) right factor of the nonzero-residual cofactor'}
                if reduced is not None:break
                if stage['orders'].get(str(k),{}).get('excluded'):continue
            result=search(P if orientation=='direct' else adjoint(P));checks=[]
            job={'orientation':orientation,'operator':encode_op(P if orientation=='direct' else adjoint(P)),
                 'qhyper':result,'classes':checks};stage['jobs'].append(job)
            for cls in result.get('classes',[]):
                check,candidate=(direct_class if orientation=='direct' else adjoint_class)(P,cls,seq)
                checks.append(check)
                if candidate is not None:reduced=candidate;stage['reduction']=check;break
            if reduced is not None:break
            stage['orders'][str(k)]={'excluded':result.get('status')=='complete' and all(c.get('excluded') for c in checks),
                                    'route':orientation,'reason':result.get('reason'),
                                    'no_first_order_right_factor':orientation=='direct' and result.get('status')=='complete' and not result.get('classes')}
        if reduced is not None:
            valid_from=max(valid_from,stage['reduction']['reduction_window']['window_start'])
            P,_=ordinary(reduced);valid_from=max(valid_from,*[regular_from(a,valid_from) for a in P if a])
            anchors=dict(seq.values)
            for n in range(valid_from,valid_from+len(P)-1):anchors[n]=seq.value(n)
            continue
        for k in slice['admissible_orders']:
            if stage['orders'].get(str(k),{}).get('excluded') or k in (1,r-1):continue
            # Complementary adjoint problem is structural, not sequence-specific.
            dual=k>r-k;power=r-k if dual else k;A=adjoint(P) if dual else P
            key=digest({'operator':encode_op(A),'k':power})
            rec=(provided or {}).get(key)
            if rec is None:
                rec=store.get(task,'reconstruction',key) if store else None
            if rec is None:
                rec=build(A,power,store,task=digest({'parent':task,'job':key}),max_degree=max_degree,progress=progress)
            if rec.get('status')=='open':stage['orders'][str(k)]={'excluded':False,'route':'exterior','reason':rec['reason']};continue
            W=decode_op(rec['operator']);verify_universal(A,power,W)
            reconstructions.append({'key':key,'input':encode_op(A),'certificate':rec})
            if store:store.put(task,'reconstruction',key,rec)
            result=search(W);resolved=[]
            for cls in result.get('classes',[]):
                basis=cls['basis']
                if len(basis)!=1:
                    resolved.append({'status':'open','reason':'parameter family requires complete exterior-system solving'});continue
                b=decode(basis[0]);a=decode(cls['base_ratio'])*sigma(b)/b
                lift,B=cyclic_lift(A,power,a)
                if B is not None:
                    if dual:
                        B=dual_right_factor(P,B);lift['original_right_factor']=encode_op(B)
                    test=seq.test(B);lift['window']=test
                    if test['annihilates_germ']:
                        stage['reduction']={'reduction':encode_op(B),'reduction_window':test};reduced=B
                    else:lift['status']='excluded_for_sequence'
                resolved.append(lift)
                if reduced is not None:break
            stage['jobs'].append({'orientation':'exterior-adjoint' if dual else 'exterior','k':power,
                                  'operator':encode_op(W),'qhyper':result,'classes':resolved})
            stage['orders'][str(k)]={'excluded':result.get('status')=='complete' and all(
                c.get('status') in ('excluded','excluded_for_sequence') for c in resolved),'route':'exterior'}
            if reduced is not None:break
        if reduced is not None:
            valid_from=max(valid_from,stage['reduction']['reduction_window']['window_start'])
            P,_=ordinary(reduced);valid_from=max(valid_from,*[regular_from(a,valid_from) for a in P if a])
            anchors=dict(seq.values)
            for n in range(valid_from,valid_from+len(P)-1):anchors[n]=seq.value(n)
            continue
        status='minimal' if all(stage['orders'].get(str(k),{}).get('excluded') for k in slice['admissible_orders']) else 'open'
        break
    if sources!=manifest():raise ValueError('minimality source changed during computation')
    result={'schema':'minimality-v1','task':task,'binding':binding,'annihilation':annihilation,
            'status':status,'minimality_verified':status=='minimal','checking_scope':'exact algebra; trusted complete Mathematica qHyper; geometric annihilation input scope retained',
            'source':sources,'backend':worker.identity,'anchors':anchored,'stages':stages,'reconstructions':reconstructions,
            'final_operator':encode_op(P)}
    if store:store.put(task,'result',digest(result),result)
    return result
