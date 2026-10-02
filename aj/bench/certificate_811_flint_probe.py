"""Light exact cross-backend probe before adopting native rational DAGs."""
import argparse,json,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'aj'),str(ROOT/'aj/bench')]
from sage.all import QQ,ZZ,PolynomialRing,lcm,load
from certificate_811_local import OUT


def load_backend():
    # Sage's broad cython_import asks for unrelated GSL pkgconfig metadata.
    # Build this FLINT-only extension directly in the private artifact dir.
    import importlib,sysconfig
    from Cython.Build import cythonize
    from setuptools import Extension,Distribution
    import sage, sage.env
    source=Path(__file__).with_name('certificate_811_flint_fraction.pyx')
    directory=OUT/'flint_backend';directory.mkdir(exist_ok=True)
    target=directory/('certificate_811_flint_fraction'+sysconfig.get_config_var('EXT_SUFFIX'))
    if not target.exists() or target.stat().st_mtime<source.stat().st_mtime:
        package=Path(sage.__path__[0]);local=Path(sage.env.SAGE_LOCAL)
        ext=Extension('certificate_811_flint_fraction',[str(source)],libraries=['flint','gmp'],
            include_dirs=[str(local/'include'),str(package/'libs/flint')],library_dirs=[str(local/'lib')])
        extensions=cythonize([ext],quiet=True,build_dir=str(directory/'cython'),compiler_directives={'language_level':3})
        dist=Distribution(dict(ext_modules=extensions));cmd=dist.get_command_obj('build_ext')
        cmd.build_lib=str(directory);cmd.build_temp=str(directory/'objects');cmd.ensure_finalized();cmd.run()
    sys.path.insert(0,str(directory));return importlib.import_module('certificate_811_flint_fraction')


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--color',type=int,default=2)
    ap.add_argument('--saved-reference',action='store_true',help='compare against previously exact Sage-normalized column')
    args=ap.parse_args()
    start=time.perf_counter();module=load_backend()
    native=module.RationalContext(2);P=PolynomialRing(QQ,names=('W','H'));K=P.fraction_field();W,H=map(K,P.gens())
    for constructor in [lambda:module.RationalContext(0),lambda:native.fraction({(0,0):1},{}),
                        lambda:native.fraction({(0,0):1},{(0,0):0}),
                        lambda:native.fraction({(-1,0):1},{(0,0):1})]:
        try:constructor()
        except (ValueError,ZeroDivisionError):pass
        else:raise ArithmeticError('invalid native rational input accepted')
    def convert(f):
        f=K(f);scale=lcm([c.denominator() for p in [f.numerator(),f.denominator()] for c in p.coefficients()])
        return native.fraction({e:ZZ(c*scale) for e,c in f.numerator().dict().items()},
                               {e:ZZ(c*scale) for e,c in f.denominator().dict().items()})
    def restore(f):
        a,b=f.dictionaries();return K(P(a))/P(b)
    cases=[K(0),K(1),(W+2*H)/(W*H-1),(W**2-H**3)/(W-H),K(1)/(2*W**2+H),W**5/H**3]
    for a in cases:
        if restore(convert(a))!=a:raise ArithmeticError('native roundtrip failed')
        for b in cases:
            if restore(convert(a)+convert(b))!=a+b:raise ArithmeticError('native addition failed')
            if restore(convert(a)*convert(b))!=a*b:raise ArithmeticError('native multiplication failed')
    data=load(str(OUT/'component1_coefficient_circuit_colors14.sobj'));nodes=data['nodes'];col=data['columns'][args.color]
    roots=sum(col['defect_nodes'],[]);needed=set();todo=list(roots)
    while todo:
        i=todo.pop()
        if i in needed:continue
        needed.add(i)
        if nodes[i][0]!='rational_leaf':todo.extend(nodes[i][1:])
    needed=sorted(needed);remaining={i:0 for i in needed}
    for i in needed:
        if nodes[i][0]!='rational_leaf':
            for j in nodes[i][1:]:remaining[j]+=1
    for i in roots:remaining[i]+=1
    def halve(f):
        def poly(p):
            if any(any(x%2 for x in e) for e in p.dict()):raise ArithmeticError('odd DAG leaf exponent')
            return P({tuple(x//2 for x in e):c for e,c in p.dict().items()})
        return K(poly(f.numerator()))/poly(f.denominator())
    def evaluate(fl):
        use=dict(remaining);values={};begin=time.perf_counter()
        for i in needed:
            node=nodes[i]
            if node[0]=='rational_leaf':
                value=halve(node[1]);values[i]=convert(value) if fl else value
            elif node[0]=='add':values[i]=values[node[1]]+values[node[2]]
            else:values[i]=values[node[1]]*values[node[2]]
            if node[0]!='rational_leaf':
                for j in node[1:]:
                    use[j]-=1
                    if not use[j]:values.pop(j,None)
        return [restore(values[i]) if fl else values[i] for i in roots],time.perf_counter()-begin
    fl,fltime=evaluate(True)
    if args.saved_reference:
        checkpoint=load(str(OUT/'component1_normalized_columns_colors14_partial.sobj'))
        record=checkpoint['columns'][args.color]
        sage=[halve(f) for row in record['defect_coefficients'] for f in row];sagetime=None
    else:sage,sagetime=evaluate(False)
    if fl!=sage:raise ArithmeticError('native rational DAG differs from independent Sage exact result')
    report=dict(color=args.color,dag_nodes=len(needed),exact_rational_coordinate_comparisons=len(fl),
        exact_roundtrips=len(cases),exact_binary_algebra_checks=2*len(cases)**2,
        invalid_input_rejections=4,
        native_seconds=fltime,sage_seconds=sagetime,speedup=sagetime/fltime if sagetime is not None else None,
        reference='saved exact Sage column' if args.saved_reference else 'fresh independent Sage evaluation',
        large_column_backends_interchanged=False,lean_kernel_checked=False,ann_all_proved=False,
        seconds=time.perf_counter()-start)
    (OUT/f'flint_rational_probe_color{args.color}.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)


if __name__=='__main__':main()
