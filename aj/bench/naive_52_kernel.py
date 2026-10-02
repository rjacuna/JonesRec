"""Measure a direct, symbolic-index Lean reduction of stored 5_2 Ahat * J.

No telescoping certificate, auxiliary recurrence, CRT check or finite-window
propagation is used. The source is TwistedSource52's proved actual Jones
channel sum. Failed proof attempts live in out/, not the proof library.

sage -python aj/bench/naive_52_kernel.py --prepare
sage -python aj/bench/naive_52_kernel.py --run --mode symbolic --seconds 180
"""
import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'aj'))
from pretty import load
from sage.all import QQ, PolynomialRing

OUT = ROOT / 'out' / 'naive_52_kernel'

def write_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def balanced(xs, empty='0', op='+'):
    if not xs:
        return empty
    if len(xs) == 1:
        return xs[0]
    m = len(xs)//2
    return '('+balanced(xs[:m], empty, op)+' '+op+' '+balanced(xs[m:], empty, op)+')'


def prepare():
    u, _ = load('5_2', 'A')
    S = PolynomialRing(QQ, names=('q', 'Q')); q, Q = S.gens()
    coefficients = [S(sum(c*q**e*Q**j for (b,j,e),c in u.items() if b == d))
                    for d in range(5)]
    if max(b for b,j,e in u) != 4:
        raise ArithmeticError('stored operator order changed')

    def polynomial(f):
        chunks = []
        for (e,j), c in sorted(f.dict().items()):
            if c.denominator() != 1:
                raise ArithmeticError('nonintegral stored coefficient')
            terms = [f'({int(c)} : R)']
            terms += ['q' if e == 1 else f'q^{int(e)}'] if e else []
            terms += ['Q' if j == 1 else f'Q^{int(j)}'] if j else []
            chunks.append(balanced(terms, op='*'))
        return balanced(chunks)

    definitions = []
    for d, f in enumerate(coefficients):
        fs = f.factor(); unit = QQ(fs.unit())
        if unit.denominator() != 1:
            raise ArithmeticError('nonintegral factor content')
        factors = [f'({int(unit)} : R)']
        for fac, power in fs:
            factors.append(f'({polynomial(fac)})^{int(power)}')
        factored = balanced(factors, op='*')
        definitions.append(f'''def a{d} {{R : Type*}} [CommRing R] (q Q : R) : R := {factored}
theorem a{d}_stored {{R : Type*}} [CommRing R] (q Q : R) :
    a{d} q Q = {polynomial(f)} := by unfold a{d}; ring
@[simp] theorem eval_a{d} {{K : Type*}} [Field K] (q Q : K) :
    (a{d} (Polynomial.C q) Polynomial.X).eval Q = a{d} q Q := by
  simp [a{d}]
''')
    op = '['+', '.join(f'({d},a{d} (Polynomial.C q) Polynomial.X)' for d in range(5))+']'
    residual = ' + '.join(f'a{d} (A^(-4 : ℤ)) ((A^(-4 : ℤ))^n) * '
                         f'Holonomic.TwistedSource52.channelSource (A^2) (n+{d})'
                         for d in range(5))
    prefix = f'''import JonesRec.Holonomic.TwistedSource52
import JonesRec.Ore.PolyAction
namespace JonesRec.Naive52KernelExperiment
open JonesRec
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option pp.maxSteps 500
open Lean Elab Tactic in
elab "checkpoint " label:str : tactic => do
  let output ← IO.getStdout
  let now ← IO.monoMsNow
  output.putStrLn s!"checkpoint {{label.getString}} at {{now}} ms"
  output.flush
{chr(10).join(definitions)}
def op {{K : Type*}} [Field K] (q : K) : Ore.PolyAction.Op K := {op}
def residual {{K : Type*}} [Field K] (A : K) (n : ℕ) : K := {residual}

/-- This only identifies the experimental residual with actual stored Ahat
acting on the braid-defined Jones source. It does not assert annihilation. -/
theorem residual_actual (n : ℕ) :
    residual (RatFunc.X : RatFunc ℚ) n =
      Ore.PolyAction.act (RatFunc.X^(-4 : ℤ)) (op (RatFunc.X^(-4 : ℤ)))
        (Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p52) n := by
  simp only [op,Ore.PolyAction.act_cons,Ore.PolyAction.act_nil,Ore.PolyAction.termAct,
    eval_a0,eval_a1,eval_a2,eval_a3,eval_a4,
    Holonomic.TwistedSource52.jones_channel_source,add_zero,residual]
  ring
#print axioms residual_actual
end
end JonesRec.Naive52KernelExperiment
'''
    OUT.mkdir(parents=True, exist_ok=True)
    write_changed(OUT/'Source.lean',prefix)

    # Only source definitions and elementary ring/sum normalization occur.
    # The tactic list explicitly excludes all recurrence/certificate lemmas.
    unfold = '''simp only [residual,a0,a1,a2,a3,a4,Holonomic.TwistedSource52.channelSource,
      Holonomic.TwistedSource52.outer,QSeries.TwistedChannel.source,
      QSeries.TwistedChannel.term,QSeries.TwistedChannel.weight]
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero]
'''
    common = prefix+'''namespace JonesRec.Naive52KernelExperiment
open JonesRec
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option pp.maxSteps 500
'''
    bodies = {
        'symbolic': unfold+'''  ring_nf
  checkpoint "normalization_finished"
  trace_state
  done
''',
        'prefixes': unfold+'''  simp only [Finset.sum_range_succ,Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_mul,pow_add]
  ring_nf
  checkpoint "normalization_finished"
  trace_state
  done
''',
        'factorials': unfold+'''  simp only [QSeries.qn,QSeries.qfac,QSeries.rf,
    Finset.sum_range_succ,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
  ring_nf
  checkpoint "normalization_finished"
  trace_state
  done
''',
        'n0': '''have hA : A ≠ 0 := Ore.QGeneric.ne_zero
  letI : Ore.QGeneric (A^2) := QSeries.RacahNewton.generic_power A 2 (by omega)
  letI : Ore.QGeneric ((A^2)^2) := QSeries.RacahNewton.generic_power (A^2) 2 (by omega)
  have hd : A^2-(A^2)⁻¹ ≠ 0 := Holonomic.HabiroKernel.quantum_unit_ne_zero (A^2)
  have hn (m : ℕ) (hm : 0 < m) : QSeries.qn (A^2) m ≠ 0 :=
    Holonomic.HabiroKernel.qn_nat_ne_zero (A^2) m hm
'''+ '  '+unfold+'''  norm_num [Finset.sum_range_succ,QSeries.qfac,QSeries.rf]
  checkpoint "finite_sum_expanded"
  field_simp ['''+', '.join(f'hn {i} (by omega)' for i in range(1,10))+''']
  all_goals simp only [QSeries.qn,zpow_neg,zpow_natCast]
  all_goals field_simp [hA,hd]
  all_goals ring
'''
    }
    for mode, body in bodies.items():
        binders = '(A : RatFunc ℚ) [Ore.QGeneric A] (n : ℕ)' if mode != 'n0' else '(A : RatFunc ℚ) [Ore.QGeneric A]'
        index = 'n' if mode != 'n0' else '0'
        write_changed(OUT/(mode+'.lean'),common+f'''-- An experimental attempt, not a library theorem.
example {binders} : residual A {index} = 0 := by
  checkpoint "proof_attempt_started"
  {body}end
end JonesRec.Naive52KernelExperiment
''')
    report = dict(knot='5_2',operator_order=4,operator_terms=len(u),
        operator_sha256=hashlib.sha256(json.dumps(sorted((list(k),int(v)) for k,v in u.items())).encode()).hexdigest(),
        actual_braid=[2,2,-1,-1,2],index='F(n)=J(n+1); QF(n)=q^n F(n)',
        q='A^(-4)',source='TwistedSource52.jones_channel_source',
        source_identity_kernel_checked=False,all_index_annihilation_proved=False,
        source_sha256=hashlib.sha256(prefix.encode()).hexdigest(),
        modes=list(bodies))
    old_path = OUT/'manifest.json'
    if old_path.exists():
        previous=json.loads(old_path.read_text())
        if previous.get('source_sha256') == report['source_sha256']:
            report['source_identity_kernel_checked']=previous.get('source_identity_kernel_checked',False)
    (OUT/'manifest.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


def run(mode, seconds):
    report = prepare()
    path = OUT/(('Source' if mode == 'source' else mode)+'.lean')
    log = OUT/(mode+'.log')
    start = time.monotonic()
    with log.open('w') as output:
        proc = subprocess.Popen(['/usr/bin/time','-l','lake','env','lean',str(path)],
            cwd=ROOT/'lean',stdout=output,stderr=subprocess.STDOUT,start_new_session=True)
        timed_out = False
        sampled_lean_rss_bytes = 0
        next_sample = 0.0
        while proc.poll() is None:
            if time.monotonic() >= next_sample:
                processes = subprocess.run(['ps','-axo','pid,ppid,rss,command'],
                    capture_output=True,text=True,check=True).stdout.splitlines()
                for row in processes:
                    fields=row.split(None,3)
                    if len(fields)==4 and fields[3].startswith('lean ') and str(path) in fields[3]:
                        sampled_lean_rss_bytes=max(sampled_lean_rss_bytes,int(fields[2])*1024)
                next_sample = time.monotonic()+2
            if time.monotonic()-start > seconds:
                import os, signal
                os.killpg(proc.pid,signal.SIGINT)
                timed_out = True
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid,signal.SIGKILL);proc.wait()
                break
            time.sleep(0.25)
    text = log.read_text()
    peak = re.search(r'(\d+)\s+maximum resident set size',text)
    footprint = re.search(r'(\d+)\s+peak memory footprint',text)
    result = dict(mode=mode,exit_code=proc.returncode,seconds=time.monotonic()-start,
        timed_out=timed_out,maximum_rss_bytes=int(peak.group(1)) if peak else None,
        peak_memory_footprint_bytes=int(footprint.group(1)) if footprint else None,
        sampled_lean_rss_bytes=sampled_lean_rss_bytes,
        source_sha256=report['source_sha256'],
        probe_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
        kernel_accepted=proc.returncode==0 and 'sorryAx' not in text,
        uses_auxiliary_recurrence=False,uses_telescoping_certificate=False,
        uses_modular_or_packed_checker=False,finite_samples_for_all_index_claim=False,
        log=str(log))
    result['outcome'] = ('accepted' if result['kernel_accepted'] else
        'wall_time_limit' if timed_out else
        'unsolved_goal' if 'error: unsolved goals' in text else 'elaboration_error')
    # On process-group interruption, time may report lake's RSS rather than
    # the Lean child's. The independently sampled child RSS remains useful.
    result['time_rss_is_child_measurement'] = not timed_out
    checkpoints = re.findall(r'checkpoint (\w+) at (\d+) ms',text)
    result['checkpoints'] = dict(checkpoints)
    if 'proof_attempt_started' in result['checkpoints'] and 'normalization_finished' in result['checkpoints']:
        result['normalization_seconds']=(int(result['checkpoints']['normalization_finished'])-
            int(result['checkpoints']['proof_attempt_started']))/1000
    (OUT/(mode+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    if mode == 'source':
        report['source_identity_kernel_checked']=result['kernel_accepted']
        (OUT/'manifest.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(result,indent=2),flush=True)
    return result


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--prepare',action='store_true')
    parser.add_argument('--run',action='store_true')
    parser.add_argument('--mode',choices=['source','symbolic','prefixes','factorials','n0'],default='symbolic')
    parser.add_argument('--seconds',type=float,default=180)
    args=parser.parse_args()
    if args.run:run(args.mode,args.seconds)
    else:print(json.dumps(prepare(),indent=2))
