"""Emit two small cleared leaves for the preserved oversized binding."""
import json
from pathlib import Path
from certificate_811_third_core_common_denominator_lean import poly,degrees
from certificate_811_target_born_dense_lean import emit,mass,M,A,sub
ROOT=Path(__file__).resolve().parents[2]
def main():
    packet=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_clear_0_zero_19.json';d=json.loads(packet.read_text());r=d['binding']
    assert r['original']['denominator']==r['residue']['denominator']==d['common_denominator']
    def p(x):return poly([[e+[0],c] for e,c in x])
    u=p(d['multipliers']['unit'])
    leaves={'Denominator':sub(M(p(r['unit']['denominator']),u),p(r['original']['denominator'])), 'Numerator':sub(A(M(p(r['unit']['numerator']),u),p(r['residue']['numerator'])),p(r['original']['numerator']))}
    ns='JonesRec.Holonomic.SavedUnitPhi0Bindings811.Channel00Zero19Cleared';dest=ROOT/'lean/JonesRec/Holonomic/SavedUnitPhi0Bindings811/Channel00Zero19Cleared';dest.mkdir(exist_ok=True);profiles=[]
    for label,e in leaves.items():
        ds=degrees(e);L=max(ds)+1;bits=max(1,mass(e).bit_length());base=1<<bits
        bound=bits*(1+sum(ds[i]*(L+1)**i for i in range(4)))
        assert bound<50000000
        f=dest/(label+'.lean')
        if f.exists():raise FileExistsError(f)
        f.write_text('\n'.join(['import JonesRec.Recon.PackedModularCircuit',f'namespace {ns}.{label}','noncomputable section','variable {K : Type*} [Field K]','set_option maxRecDepth 100000','set_option maxHeartbeats 3000000','set_option exponentiation.threshold 100000000',f'def circuit : Recon.PolynomialCircuit.Expr 4 := {emit(e)}','theorem checked (v N Z Y : K) : Recon.PolynomialCircuit.eval ![v,N,Z,Y] circuit = 0 := by',f'  exact Recon.PolynomialCircuit.check_sound circuit {L} {base} [{base}] 0 (by decide) ![v,N,Z,Y]','#print axioms checked','end',f'end {ns}.{label}'])+'\n')
        profiles.append(dict(path=str(f),degrees=ds,packed_bits_bound=bound))
    out=packet.parent/'actual_saved_unit_phi0_packed_profile.json';out.write_text(json.dumps(profiles,indent=2)+'\n');print(json.dumps(profiles))
if __name__=='__main__':main()
