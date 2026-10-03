"""Bind the tiny actual canceled W1[11,11] pilot to its retained recipe."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'
def main():
    source=OUT/'actual_integrated_third_core_eliminator_families.json';packet=json.loads(source.read_text())
    row=packet['rows'][20]
    if (row['family'],row['channel'])!=('missing_unit',5):raise ArithmeticError('family ordering')
    record=row['coordinates'][11]
    if record['column']!=11 or len(record['zero_recipe'])!=1:raise ArithmeticError('recipe selection')
    actual=record['zero_recipe'][0][1]
    coefficient=record['zero_recipe'][0][0]
    if [i for i,c in row['zero'] if c==coefficient] != [11]:
        raise ArithmeticError('original primitive source index changed')
    if len(record['selected_recipe'])!=1 or record['linear_recipe']:
        raise ArithmeticError('actual selected recipe support changed')
    sa,sb=record['selected_recipe'][0]
    if [i for i,c in row['selected'] if c==sa] != [36]:
        raise ArithmeticError('original selected source index changed')
    def p(terms):return [[list(e),str(c)] for e,c in terms]
    def c(n,d):return dict(numerator=p(n),denominator=p(d))
    expected=dict(numerator=[
        c([((4,2,0),-1),((0,0,0),1)],[((4,2,0),1)]),
        c([((4,2,0),1),((0,0,0),-1)],[((6,4,0),1)])],
        denominator=[c([((0,0,0),-1)],[((2,0,0),1)]),
            c([((0,0,0),1)],[((0,0,0),1)])])
    if actual!=expected:raise ArithmeticError('actual W1[11,11] literal changed')
    selected_expected=dict(numerator=[c([((0,0,0),1)],[((0,0,0),1)])],
        denominator=[c([((0,0,0),-1)],[((2,0,0),1)]),
            c([((0,0,0),1)],[((0,0,0),1)])])
    if sb!=selected_expected:raise ArithmeticError('actual selected36 literal changed')
    b0_expected=c([((4,4,0),1),((2,2,1),-2),((0,0,2),1)],
        [((12,8,2),1),((12,6,3),-1),((10,8,1),-2),((10,6,2),2),
         ((8,8,0),1),((8,6,1),-1),((6,4,2),-1),((6,2,3),1),
         ((4,4,1),2),((4,2,2),-2),((2,4,0),-1),((2,2,1),1)])
    if packet['scalar_node'][2]!=b0_expected:
        raise ArithmeticError('actual affine b0 coefficient changed')
    if record['target']!=dict(numerator=[b0_expected],
        denominator=[c([((0,0,0),1)],[((0,0,0),1)])]):
        raise ArithmeticError('actual target b0 fraction changed')
    def polynomial(entries):return {tuple(e):int(a) for e,a in entries if int(a)}
    # Replay the precise two factored auxiliary coefficients, with no
    # approximate evaluations or merely degree/shape comparison.
    def multiply(a,b):
        out={}
        for e,x in a.items():
            for f,y in b.items():
                g=tuple(i+j for i,j in zip(e,f));out[g]=out.get(g,0)+x*y
        return {e:x for e,x in out.items() if x}
    bn=polynomial(b0_expected['numerator']);bd=polynomial(b0_expected['denominator'])
    color={(4,2,0):1,(0,0,0):-1}
    if polynomial(sa['numerator'])!=multiply(bn,color) or polynomial(sa['denominator'])!=multiply(bd,{(2,0,0):1}):
        raise ArithmeticError('selected auxiliary factorization')
    if polynomial(coefficient['numerator'])!=multiply(bn,{(4,2,0):1}) or multiply(polynomial(coefficient['denominator']),{(2,2,0):1})!=multiply(bd,color):
        raise ArithmeticError('zero auxiliary factorization')
    for raw,wanted in [(sa['numerator'],multiply(bn,color)),
                       (coefficient['numerator'],multiply(bn,{(4,2,0):1}))]:
        changed=polynomial(raw);changed[next(iter(changed))]+=1
        if changed==wanted:raise ArithmeticError('auxiliary coefficient mutation escaped')
    bad=json.loads(json.dumps(actual));bad['numerator'][0]['numerator'][0][1]='1'
    if bad==expected:raise ArithmeticError('coefficient mutation escaped')
    report=dict(schema='actual.third.weight11.literal.readback.v1',source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
        family=20,column=11,source_family='zero',source_index=11,exact_literal_nested_fraction_bound=True,
        selected_source_index=36,exact_selected_fraction_bound=True,
        actual_affine_target_b0_bound=True,
        exact_factored_auxiliary_coefficients_replayed=True,
        mutations_rejected=3,kernel_module='JonesRec.Holonomic.ThirdSourceTensorWeightPilot811',
        kernel_theorem='actual_portable_weight11',kernel_checked=False,ann_all_proved=False)
    report['actual_coefficient_theorem']='actual_coefficient20_11'
    dest=OUT/'actual_integrated_third_weight11_literal_readback.json';dest.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)
if __name__=='__main__':main()
