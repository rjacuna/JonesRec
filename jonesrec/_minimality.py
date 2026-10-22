"""Display the factor coverage and exact residual data in minimality results."""
from ._algebra import rings


def checked_lines(data):
    result=data.get('certificate',{})
    if not result:return []
    offset=data.get('index_start',0)
    field,q,Q,_=rings()
    numeric=result.get('schema')=='minimality-numeric-v1'
    g=result.get('specialization',{}).get('g') if numeric else None
    lines=[]
    if data.get('sequence_name'):
        lines.append(f'Function f: {data["sequence_name"]}; first index: {offset}.')
    if g is not None:
        lines.append(f'Specialization: q = {g}; endpoint degrees preserved: '
                     f'{result["specialization"].get("horizontal",False)}.')

    def coefficient(encoded):
        if numeric:
            def poly(rows):return sum((field(n)/d*Q**j for j,n,d in rows),field(0))
            return poly(encoded[0])/poly(encoded[1])
        def poly(rows):return sum((field(n)/d*q**e*Q**j for e,j,n,d in rows),field(0))
        return poly(encoded['num'])/poly(encoded['den'])

    def operator(encoded):
        from .api import Operator
        scale=field(g if numeric else q)**(-offset)
        coefficients=[coefficient(a) for a in encoded]
        return str(Operator([field(a.numerator()(q,scale*Q))/
                             field(a.denominator()(q,scale*Q)) for a in coefficients],
                            operator_class='H'))

    number=0
    def witness(check):
        nonlocal number
        window=check.get('window',check)
        factor=window.get('factor')
        residuals=window.get('residuals',[])
        for j,item in enumerate(residuals):
            n,value=(item if isinstance(item,list) else (window['window_start']+j,item))
            if str(value)=='0':continue
            number+=1
            if factor:
                lines.append(f'P_{number} (E-degree {len(factor)-1}) = {operator(factor)}')
            suffix=f' at q = {g}' if numeric else ''
            lines.append(f'(P_{number} f)({n+offset}) = {value} != 0{suffix}.')
            return

    stages=([result] if numeric else result.get('stages',[]))
    for i,stage in enumerate(stages):
        if len(stages)>1:lines.append(f'Stage {i+1}:')
        classical=stage.get('classical',{})
        order=classical.get('order',len(stage.get('operator',[]))-1)
        if numeric and not classical:order=result.get('binding',{}).get('stored_operator',{}).get('order',order)
        remaining=stage.get('admissible_orders',classical.get('admissible_orders',[]))
        excluded=[k for k in range(1,order) if k not in remaining]
        if excluded:lines.append(f'Factor degrees ruled out at q = 1: {excluded}.')
        lines.append(f'Remaining proper right-factor degrees: {remaining}.')
        for factor in classical.get('factors',[]):
            lines.append(f'q = 1 factor: {factor["polynomial"]}, multiplicity {factor["multiplicity"]}.')
        nonzero=stage.get('nonzero')
        if nonzero:
            suffix=f' at q = {g}' if numeric else ''
            lines.append(f'Nonzero sequence: f({nonzero["index"]+offset}) = {nonzero["value"]} != 0{suffix}.')
        for job in stage.get('jobs',[]):
            orientation=job.get('orientation','direct')
            complete=job.get('complete',job.get('qhyper',{}).get('status')=='complete')
            sufficient_cofactor=(numeric and orientation=='adjoint' and not complete
                and any(check.get('excluded') and
                        check.get('route')=='nonzero-cofactor-no-first-order-factor'
                        for check in stage.get('orders',{}).values())
                and any(check.get('annihilates_germ') is False for check in job.get('checks',[])))
            if sufficient_cofactor:
                lines.append('Adjoint search stopped after finding a sufficient cofactor.')
            else:
                lines.append(f'{orientation} factor enumeration: {"complete" if complete else "partial"}.')
            families=job.get('families',[])
            for j,check in enumerate(job.get('checks',job.get('classes',[]))):
                if numeric and j<len(families) and orientation=='direct':
                    lines.append(f'Family {j+1}: {len(families[j])} basis operator(s); tested by their least common left multiple.')
                witness(check)
                if 'residual_row' in check:
                    for factor in check.get('residual_factors',[]):
                        lines.append(f'Residual family operator: {operator(factor)}')
                    lines.append(f'Weighted residual row at n = {check["residual_index"]+offset}: '
                                 f'{check["residual_row"]}; '
                                 f'zero kernel: {check.get("excluded",False)}.')
                if check.get('status') in ('excluded','open'):
                    lines.append(check.get('reason',check['status']))
            for check in job.get('first_checks',[]):witness(check)
        for degree,check in stage.get('orders',{}).items():
            verdict='excluded' if check.get('excluded') else 'unresolved'
            route=check.get('route','factor/residual check')
            if route=='nonzero-cofactor-no-first-order-factor':
                route='nonzero cofactor residual and no degree-1 right factors'
            if check.get('no_first_order_right_factor'):route='no first-order right factors'
            lines.append(f'E-degree {degree}: {verdict} ({route}).')
        if stage.get('reduction'):lines.append('An annihilating proper factor was found; continuing with the reduced operator.')
    return lines
