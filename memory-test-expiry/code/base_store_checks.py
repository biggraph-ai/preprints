"""Checks added with the fixed base store (Section 3) and the finite question sets of Theorem 4.
1. Theorem 1 when questions have different numbers a_q of fixed rivals.
2. Theorems 2 and 3 when some questions start with fixed rivals and all share one store.
3. Theorem 4(ii): finite, equally weighted question sets, in exact fractions."""
import numpy as np
from fractions import Fraction as Fr
from math import lcm
from scipy.optimize import linprog
from math import comb
from decimal import Decimal as mpf, getcontext
from scipy.stats import binom
from scipy.optimize import brentq

rng = np.random.default_rng(0)
F = lambda k, n, p: binom.cdf(k - 1, n, p) if k > 0 else 0.0

# 1a. The fact used in the proof: at equal scores now, more room falls at least as fast.
getcontext().prec = 50
def Fm(k, n, p):
    return sum(comb(n, i) * p**i * (1 - p)**(n - i) for i in range(k))
def inv(k, n, y):
    lo, hi = mpf(0), mpf(1)
    for _ in range(170):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if Fm(k, n, mid) > y else (lo, mid)
    return lo
bad = 0; cases = 0
for _ in range(150):
    k = int(rng.integers(2, 8)); n = int(rng.integers(k, 80)); N = n + int(rng.integers(1, 300)); y = mpf(float(rng.uniform(.001, .999)))
    bad += Fm(k - 1, N, inv(k - 1, n, y)) < Fm(k, N, inv(k, n, y)) - mpf(10)**-25; cases += 1
print('T1 fact: violations', bad, 'of', cases)
# 1b. The theorem itself with mixed a_q.
bad = 0
for _ in range(300):
    k = int(rng.integers(1, 7)); n = int(rng.integers(k, 60)); N = n + int(rng.integers(1, 200)); Q = int(rng.integers(1, 12))
    a = rng.integers(0, k + 2, Q); p = [mpf(float(v)) for v in rng.beta(.6, rng.choice([2, 20, 60]), Q)]
    Rn = sum(Fm(k - int(i), n, v) if i < k else mpf(0) for i, v in zip(a, p)) / Q; RN = sum(Fm(k - int(i), N, v) if i < k else mpf(0) for i, v in zip(a, p)) / Q
    if not 0 < Rn < 1: continue
    bad += not (Fm(k, N, inv(k, n, Rn)) - mpf(10)**-25 <= RN <= Rn)
print('T1 with fixed rivals: violations', bad, 'of 300')

# 2. One shared store: each fresh memory has one u, and outranks the evidence of q when u < p_q.
d, rho, eta = .05, .95, .02
def growth(j, k, n, d):
    ps = brentq(lambda p: F(j, n, p) - d, 1e-12, 1 - 1e-12); lo, hi = 0, 1
    while F(k - j + 1, hi, ps) >= rho: hi *= 2
    while hi - lo > 1:
        m = (lo + hi) // 2; lo, hi = (m, hi) if F(k - j + 1, m, ps) >= rho else (lo, m)
    return lo
worst2 = worst3 = 0
for _ in range(400):
    k = int(rng.integers(1, 7)); j = int(rng.integers(1, k + 1)); n = int(rng.integers(max(j, 20), 400)); Q = int(rng.integers(1, 15))
    a = rng.integers(0, j + 1, Q) * (rng.random(Q) < .5); p = rng.uniform(0, 3 * j / n, Q)
    M = growth(j, k, n, d); M3 = growth(j, k, n, d * eta)
    U = np.sort(rng.random((2000, n)), axis=1); C = np.array([[np.searchsorted(u, v) for v in p] for u in U])   # fresh rivals now
    now = a + C; future = np.array([[F(k - int(x), M, v) for x in range(k + 1)] for v in p]); fut3 = np.array([[F(k - int(x), M3, v) for x in range(k + 1)] for v in p])
    r = np.minimum(now, k); q = np.arange(Q)
    worst2 = max(worst2, np.mean((now < j).all(1) & (future[q, r].mean(1) < rho)))
    worst3 = max(worst3, np.mean(fut3[q, r].mean(1) < ((now < j).mean(1) - eta) * rho))
print('T2 with fixed rivals: worst false-promise rate', worst2, '| T3:', worst3, '(limit 0.05, 400 settings, 2000 stores each)')

# 3. Equal weights. Best degree-n fit to x^N, its n+2 extreme points moved to nearby fractions, weights 1/prod(x_i - x_j).
def points(n, N):
    x = np.unique(np.r_[(1 + np.cos(np.linspace(0, np.pi, 3000))) / 2, 1 - np.geomspace(1e-7, .2, 3000)])
    T = np.cos(np.outer(np.arccos(np.clip(2 * x - 1, -1, 1)), np.arange(n + 1))); f = x**N; o = np.ones((len(x), 1))
    r = linprog(np.r_[np.zeros(n + 1), 1], A_ub=np.block([[T, -o], [-T, -o]]), b_ub=np.r_[f, -f], bounds=[(None, None)] * (n + 1) + [(0, None)], method='highs')
    e = f - T @ r.x[:-1]; P = []; s = 0
    for i in range(len(x)):
        if abs(e[i]) < .9 * r.fun: continue
        if np.sign(e[i]) != s: P.append(i); s = np.sign(e[i])
        elif abs(e[i]) > abs(e[P[-1]]): P[-1] = i
    return x[P], r.fun
for n in (3, 5, 10):
    N = 20 * n * n; x, E = points(n, N); assert len(x) == n + 2
    X = [Fr(float(v)).limit_denominator(2000) if v < 1 else Fr(1) for v in x]; assert len(set(X)) == n + 2
    w = []
    for i, u in enumerate(X):
        z = Fr(1)
        for m, v in enumerate(X):
            if m != i: z *= u - v
        w.append(1 / z)
    s = sum(v for v in w if v > 0); w = [v / s for v in w]
    exact = all(sum(v * u**i for v, u in zip(w, X)) == 0 for i in range(n + 1)); L = lcm(*[v.denominator for v in w])
    print('T4 n', n, 'N', N, 'equal at every size up to n:', exact, '| gap at N', round(abs(float(sum(v * u**N for v, u in zip(w, X)))), 3), '| best possible', round(2 * E, 3), '| questions per set about 10^%d' % (len(str(L)) - 1))
