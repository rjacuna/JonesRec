"""Independent literal readback of every common coefficient guard input."""
import hashlib,json,re
from pathlib import Path
from certificate_lean_original_readback import decode
ROOT=Path(__file__).resolve().parents[2];OUT=ROOT/'out/holonomic_source/parallel_811'

def main():
    artifact=OUT/'actual_integrated_second_two_primitive.json';bank=json.loads(artifact.read_text())
    guard=OUT/'actual_integrated_second_two_primitive_coefficient_guard_export.json';report=json.loads(guard.read_text())
    source=ROOT/'lean/JonesRec/Holonomic/SecondSourceTwoPrimitiveCoefficientGuards811.lean'
    defs=dict(re.findall(r'^def (Den\d+) : Expr 3 := (.+)$',source.read_text(),re.M))
    actual_den=set()
    for row in bank['records']:
        for role in ['weight','original_connection']:
            for k in ['numerator','denominator']:
                for value in row[role][k]:actual_den.add(tuple(sorted((tuple(e),int(c)) for e,c in value['denominator'] if int(c))))
        actual_den.add(tuple(sorted((tuple(e),int(c)) for e,c in row['upper']['denominator'] if int(c))))
    seen=set();mutations=0
    for leaf in report['denominators']:
        expected={tuple(e):int(c) for e,c in leaf['terms'] if int(c)}
        got=decode(defs['Den'+str(leaf['index'])],3)
        if got!=expected:raise ArithmeticError('Guard polynomial input differs')
        seen.add(tuple(sorted(got.items())))
        mutant=dict(got);mutant[(0,0,0)]=mutant.get((0,0,0),0)+1
        if not mutant[(0,0,0)]:del mutant[(0,0,0)]
        if mutant==expected:raise ArithmeticError('Guard mutation escaped')
        mutations+=1
    if seen!=actual_den or len(defs)!=len(actual_den):raise ArithmeticError('Incomplete or extra guard polynomial')
    if report['input_sha256']!=hashlib.sha256(artifact.read_bytes()).hexdigest():raise ArithmeticError('Artifact hash differs')
    result=dict(status='independent_common191_coefficient_guard_readback',denominators=len(seen),mutations_rejected=mutations,
        artifact_sha256=report['input_sha256'],lean_source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),kernel_checked=False)
    (OUT/'actual_integrated_second_two_primitive_coefficient_guard_readback.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)

if __name__=='__main__':main()
