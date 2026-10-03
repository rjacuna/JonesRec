"""Export kernel-checkable actual edge/orbit/class coverage arithmetic.

Reuses the existing generated SysHints data, excluding all mkWit inverses.
Each coverage field is checked separately. Shared irreducibility and window
divisibility remain SysFacts obligations; per-class packed leaves are separate.
"""
import argparse
import json
from pathlib import Path
import re
from factor_811_syscert_export import export
ROOT=Path(__file__).resolve().parents[1]


def produce(cert,order):
    ns='JonesRec.Ore.Sys.K811Q2Order'+str(order)
    source=(ROOT/'lean/JonesRec/Ore/Check/K811N'/('Rec'+str(order)+'.lean')).read_text()
    hint=source[source.index('def h'+str(order)+' :'):source.index('\nend JonesRec.Ore.Check.K811N')]
    hint=hint.replace('def h'+str(order)+' : SysHints c'+str(order),'def h : SysHints c')
    hint=re.sub(r'  wits := .*','  wits := []',hint)
    coverage=(ROOT/'lean/JonesRec/Ore/Sys/SystemCoverage.lean').read_text()
    fields=coverage[coverage.index('structure SysCoverageChecks'):coverage.index('theorem no_rightFactor_of_system_with_class_exclusions')]
    fields=re.sub(r'/\-.*?\-/','',fields,flags=re.S)
    field_matches=list(re.finditer(r'^  (\w+) : (.*)',fields,re.M))
    declarations=[]; names=[]
    for i,m in enumerate(field_matches):
        predicate=fields[m.start()+len('  '+m[1]+' : '):field_matches[i+1].start() if i+1<len(field_matches) else len(fields)].strip()
        predicate=re.sub(r'\br\b','sourceRows',predicate)
        unfold={'can':'SysCert.CanOK','edge':'SysCert.EdgeOK','deg':'SysCert.DegDec'}.get(m[1])
        proof=('unfold '+unfold+'; ' if unfold else '')+'decide +kernel'
        declarations.append('theorem cover_'+m[1]+' : '+predicate+' := by '+proof)
        declarations.append('#print axioms cover_'+m[1])
        names.append(m[1])
    header=export(cert,order).replace('import JonesRec.Ore.Sys.SystemPacked','import JonesRec.Ore.Sys.SystemCoverage')
    return header+'\nnamespace '+ns+'\n'+hint+'\n'+'\n'.join(declarations)+'''\ntheorem source_coverage : SysCoverageChecks c h sourceRows := {\n'''+ '\n'.join('  '+name+' := cover_'+name for name in names)+'\n}\nend '+ns+'\n#print axioms '+ns+'.source_coverage\n'


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--certificate',default=ROOT/'out/mincert/8_11_g2_system.json',type=Path)
    ap.add_argument('--order',type=int,choices=[1,2,3,11,12],required=True)
    ap.add_argument('--output',required=True,type=Path)
    args=ap.parse_args()
    args.output.write_text(produce(json.loads(args.certificate.read_text()),args.order))
