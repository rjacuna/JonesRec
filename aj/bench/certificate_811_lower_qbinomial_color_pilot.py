"""Small actual lower8+alpha3 color relay, using portable original fractions.

Only Python modular arithmetic on matrices of size10 is used.  A genuine
finite q-binomial source identity supplies the seed.  Both the true first
child and alpha3 top are retained.  Pure lower8 rows are extracted by
eliminating the auxiliary alpha3 columns, never by declaring a target zero.
"""
import hashlib
import json
from functools import lru_cache
from pathlib import Path
from time import perf_counter

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'out/holonomic_source/parallel_811'
PRIME = 1000003
V = 4
BASE = 2
GROUPS = [0, 1, 2, 4, 5, 6, 7, 10]
DESCRIPTORS = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0),
               (1, 0, 1), (1, 0, 2), (1, 1, 0)]


def inv(a):
    if not a % PRIME:
        raise ValueError('actual source or original fraction guard vanishes')
    return pow(a, -1, PRIME)


@lru_cache(None)
def qi(m):
    return (pow(V, m, PRIME)-pow(V, -m, PRIME))*inv(V-inv(V)) % PRIME


@lru_cache(None)
def fac(m):
    if m < 0:
        raise ValueError('factorial outside actual finite support')
    return 1 if not m else fac(m-1)*qi(m) % PRIME


def top(alpha, n, labels):
    j = n+1
    a = pow(-1, alpha*j, PRIME)*pow(V, alpha*j*(j+1), PRIME)*qi(2*j+1) % PRIME
    for k in labels:
        a = a*fac(j+k)*inv(fac(j-k)) % PRIME
    return a


def channel(alpha, n, labels):
    result = 0
    for j in range(max(labels, default=0), n+1):
        a = pow(-1, alpha*j, PRIME)*pow(V, alpha*j*(j+1), PRIME)*qi(2*j+1) % PRIME
        for k in labels:
            a = a*fac(j+k)*inv(fac(j-k)) % PRIME
        result = (result+a) % PRIME
    return result


def h(n, k):
    return pow(-1, k, PRIME)*fac(n-k)*inv(fac(k)**2*fac(n+k+1)) % PRIME


def first8(n):
    N = pow(V, n, PRIME)
    result = [0]*8
    for k in range(n+1):
        X = pow(V, 2*k, PRIME)
        shape = [1, pow(V, 4, PRIME)*N*N*inv(pow(V, 4, PRIME)*N*N*X-1) % PRIME,
                 V*V*inv(V*V*X-1) % PRIME]
        a = [channel(2, n, [k]), top(2, n, [k])]
        b = [channel(-1, n, [k, 0]), top(-1, n, [k, 0])]
        for i, (x, y, z) in enumerate(DESCRIPTORS):
            result[i] = (result[i]+h(n, k)*shape[z]*a[x]*b[y]) % PRIME
    U = pow(-1, n+1, PRIME)*fac(2*n+2)*inv(fac(n+1)**2) % PRIME
    result[7] = U*top(2, n, [])*top(-1, n, [0]) % PRIME
    return result


def gauge(n):
    return pow(-1, n, PRIME)*pow(V, -n*n-2*n, PRIME) % PRIME


def alpha3(n):
    return [gauge(n)*channel(3, n, []) % PRIME, gauge(n)*top(3, n, []) % PRIME]


def rref(rows):
    A = [[x % PRIME for x in row] for row in rows]
    pivots, i = [], 0
    for j in range(len(A[0]) if A else 0):
        candidate = next((k for k in range(i, len(A)) if A[k][j]), None)
        if candidate is None:
            continue
        A[i], A[candidate] = A[candidate], A[i]
        t = inv(A[i][j]);A[i] = [x*t % PRIME for x in A[i]]
        for k in range(len(A)):
            if k != i and A[k][j]:
                t = A[k][j];A[k] = [(x-t*y) % PRIME for x, y in zip(A[k], A[i])]
        pivots.append(j);i += 1
        if i == len(A):
            break
    return A[:i], pivots


def rowmul(row, M):
    return [sum(a*M[i][j] for i, a in enumerate(row)) % PRIME for j in range(len(M[0]))]


def matmul(A, B):
    return [rowmul(row, B) for row in A]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % PRIME


def main():
    started = perf_counter()
    face_path = OUT / 'actual_integrated_second_face_sources.json'
    qbinomial_path = OUT / 'actual_lower_qbinomial_transform.json'
    face = json.loads(face_path.read_text())
    original = face['lower_transports']['3']['entries']
    fractions = {(i, k): original[4*g][4*k] for i, g in enumerate(GROUPS) for k in range(11)}
    def scalar(record, n):
        xs = [V, pow(V, n, PRIME), 1, 1]
        def poly(terms):
            return sum(int(a)*inv(int(b))*pow(xs[0], e[0], PRIME)*pow(xs[1], e[1], PRIME)
                       for e, a, b in terms) % PRIME
        return poly(record['numerator'])*inv(poly(record['denominator'])) % PRIME
    def first_color(n):
        N = pow(V, n, PRIME)
        C = (pow(V, 6, PRIME)*pow(N, 4, PRIME)-1) % PRIME
        T = (pow(V, 4, PRIME)*N*N-1) % PRIME
        mixed = pow(V, 4, PRIME)*N*N*inv(C) % PRIME
        closed = -C*inv(V*V*N*N*T) % PRIME
        selftop = V*V*inv(T) % PRIME
        E = [[0]*8 for _ in range(11)]
        for i, g in enumerate(GROUPS):E[g][i] = 1
        E[3][1], E[3][2] = PRIME-1, mixed
        E[8][4], E[8][6] = PRIME-1, mixed
        E[9][5], E[9][6] = closed, selftop
        M = [[scalar(fractions[i, k], n) for k in range(11)] for i in range(8)]
        outside_ratio = pow(V, -4*n-6, PRIME)*pow(qi(n+1)*inv(qi(n+2)), 3, PRIME) % PRIME
        return [[x*inv(outside_ratio) % PRIME for x in row] for row in matmul(M, E)]
    def alpha_color(n):
        ratio = -pow(V, -2*n-3, PRIME) % PRIME
        top_ratio = -pow(V, 6*n+12, PRIME)*qi(2*n+5)*inv(qi(2*n+3)) % PRIME
        return [[ratio, ratio], [0, ratio*top_ratio % PRIME]]
    matrices = {}
    source_checks = []
    for n in range(BASE, BASE+10):
        A, B = first_color(n), alpha_color(n)
        old, new = first8(n), first8(n+1)
        if [dot(row, old) for row in A] != new:
            raise ArithmeticError('portable original lower44 color fails actual first8 source')
        old3, new3 = alpha3(n), alpha3(n+1)
        if [dot(row, old3) for row in B] != new3 or old[0] != old3[0]:
            raise ArithmeticError('actual q-binomial gauge/top/color source bridge fails')
        joint = [[0]*10 for _ in range(10)]
        for i in range(8):joint[i][:8] = A[i]
        for i in range(2):joint[8+i][8:] = B[i]
        matrices[n] = joint
        source_checks.append(dict(n=n,actual_first8_shift=True,actual_alpha3_shift=True,
                                  actual_qbinomial_readout=True,true_first_child_retained=True))
    seed = [1]+[0]*7+[PRIME-1, 0]
    rows = []
    for j in range(11):
        row = list(seed)
        for n in reversed(range(BASE, BASE+j)):row = rowmul(row, matrices[n])
        if dot(row, first8(BASE)+alpha3(BASE)):
            raise ArithmeticError('actual joint color relay contraction fails')
        rows.append(row)
    # Eliminate the two genuine auxiliary source columns first.  Carry
    # weights so the resulting lower8 rows retain their seed/color recipes.
    A = [[row[8], row[9]]+row[:8]+[int(i == j) for j in range(len(rows))]
         for i, row in enumerate(rows)]
    reduced, pivots = rref(A)
    pure = [dict(row8=row[2:10],joint_seed_color_weights=row[10:])
            for row in reduced if not any(row[:2]) and any(row[2:10])]
    for rec in pure:
        replay = [sum(w*row[i] for w, row in zip(rec['joint_seed_color_weights'], rows)) % PRIME for i in range(10)]
        if replay != rec['row8']+[0, 0] or dot(rec['row8'], first8(BASE)):
            raise ArithmeticError('pure actual lower8 auxiliary elimination fails')
    report = dict(schema='actual.lower.first.qbinomial.color.pilot.v1',field=dict(prime=PRIME,v=V,n=BASE),
                  sources=[dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),bytes=p.stat().st_size)
                           for p in [face_path,qbinomial_path]],
                  actual_lower_groups=GROUPS,original44_row_selectors=[4*g for g in GROUPS],
                  gauge='g(n)=(-1)^n*v^(-n^2-2n)',
                  actual_alpha3_state='g(n)*[vertexOne(v,3,n,0),vertexWeight(v,3,n+1)*qn(v,2n+3)]',
                  alpha3_color_matrix='[[-v^-3*N^-2,-v^-3*N^-2],[0,v^9*N^4*qn(v,2n+5)/qn(v,2n+3)]]',
                  actual_seed_source_identity='first8(n)[0]=g(n)*vertexOne(v,3,n,0)',
                  seed_source_kernel='LowerQBinomialSource811.actual_lower_transform',
                  original_color8_extraction='select(originalLower44Color*originalEl44x32, firstRows8*4, lowerCols8*4)/outsideColorRatio(n,k3=0)',
                  outside_color_ratio='v^(-4n-6)*(qn(v,n+1)/qn(v,n+2))^3',
                  source_checks=source_checks,actual_joint_source_at_base=first8(BASE)+alpha3(BASE),
                  joint_color_matrices=matrices,joint_seed_color_rows=rows,
                  joint_prefix_ranks=[len(rref(rows[:j])[1]) for j in range(1,len(rows)+1)],
                  pure_lower8_rows=pure,pure_lower8_rank=len(rref([r['row8'] for r in pure])[1]),
                  lower32_tensor_tail_source_identity_required=True,
                  candidate_lift_recipe=dict(lower174_slots=[130,162],main_moment_bank_starts=[0,174,348,522,696,870],
                      per_bank_slot='bankStart+130+4*firstCoordinate+tailCoordinate',actual_tail_coordinates=4,
                      preserve_frame12_and_future12=True,preserve_born55_and_both_born_faces=True),
                  original52_span_comparison_complete=False,raw_target_projection_complete=False,
                  required_generic_guards=['v != 0','qn(n+1),qn(n+2),qn(2n+3) != 0',
                                           'all original lower44 color and El coefficient preproduct guards',
                                           'any auxiliary-elimination pivot guard or explicit singular branch'],
                  characteristic_zero=False,kernel_color8_and_alpha3_binding_complete=False,
                  pure_lower8_kernel_source_binding_complete=False,unchanged_raw_operator_sha256=
                      '519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41',
                  independent_target_vanishing_premise=False,ann_all_proved=False,seconds=perf_counter()-started)
    destination = OUT / 'actual_lower_qbinomial_color_first8_pilot.json'
    if destination.exists():raise ValueError('preserve completed q-binomial pilot')
    destination.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(path=str(destination),sha256=hashlib.sha256(destination.read_bytes()).hexdigest(),
                         joint_prefix_ranks=report['joint_prefix_ranks'],pure_lower8_rank=report['pure_lower8_rank'],
                         source_checks=len(source_checks),seconds=report['seconds'])),flush=True)


if __name__ == '__main__':main()
