"""Checks for "How Big Must a Planning Graph Be?".  Python 3.8+, standard library only.

Hard model: state x in [0,1]^d, action a in [0,1]^d, next state k*x + (1-k)*a, max-norm, 0 < k < 1.
The checks test finite cases. They support the proofs and do not replace them."""
import csv, itertools, math, random
from fractions import Fraction as F
from pathlib import Path

random.seed(20261225)
DATA = Path(__file__).resolve().parent.parent / "data"
DATA.mkdir(exist_ok=True)
failures, lines = [], []


def report(name, ok, text):
    lines.append(f"[{'ok' if ok else 'FAILED'}] {name}: {text}")
    print(lines[-1])
    if not ok:
        failures.append(name)


def save(name, header, rows):
    with open(DATA / name, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(rows)


def nodes_1d(k, e, H=None):
    """Grid nodes per dimension; H=None means plans of any length."""
    span = 1 - (0 if H is None else k ** (H + 1))
    return math.ceil(span / (2 * e * (1 - k)) - 1e-9)


def nearest(m, y):
    return min(m - 1, int(y * m))


# 1. One dimension: every state on the slow climb needs its own node (exact arithmetic).
rows, ok = [], True
for k, e in [(F(9, 10), F(1, 20)), (F(4, 5), F(1, 20)), (F(1, 2), F(1, 10)), (F(19, 20), F(1, 25))]:
    c = 2 * e * F(1001, 1000)
    xs = [F(0)]
    while xs[-1] + c <= 1:
        xs.append(k * xs[-1] + (1 - k) * (xs[-1] + c))
    distinct = all(xs[t] - xs[s] > 2 * e * (1 - k ** (t - s)) for s in range(len(xs)) for t in range(s + 1, len(xs)))
    m = math.ceil(1 / (2 * e * (1 - k)))
    ok &= distinct and len(xs) <= m
    rows.append([float(k), float(e), len(xs), m])
save("one_dimension.csv", ["kappa", "eps", "nodes_needed", "nodes_enough"], rows)
report("1 climb", ok, "; ".join(f"kappa={r[0]}, eps={r[1]}: {r[2]} needed, {r[3]} enough" for r in rows))

# 2. The grid map stays within eps on random and greedy plans.
rows, ok = [], True
for k, e in [(0.9, 0.05), (0.8, 0.05), (0.5, 0.1)]:
    m, worst = nodes_1d(k, e), 0.0
    for trial in range(200):
        x, v = 0.0, 0
        for _ in range(300):
            q = (v + .5) / m
            if trial % 2:
                a = random.random()
            else:
                a = max((j / 50 for j in range(51)), key=lambda a: abs(
                    k * x + (1 - k) * a - (nearest(m, k * q + (1 - k) * a) + .5) / m))
            v = nearest(m, k * q + (1 - k) * a)
            x = k * x + (1 - k) * a
            worst = max(worst, abs(x - (v + .5) / m))
    ok &= worst <= e + 1e-9
    rows.append([k, e, m, round(worst, 6)])
save("grid_error.csv", ["kappa", "eps", "nodes", "worst_error"], rows)
report("2 grid map", ok, "; ".join(f"eps={r[1]}: worst error {r[3]:.4f}" for r in rows))


# 3. The adversary of the one-dimensional proof breaks every map that is too small.
def break_map(k, e, m, step, label):
    """Climb until a node repeats, then repeat that loop. Returns the largest error met."""
    c = 2 * e * 1.001
    x, v, seen, plan, xs = 0.0, 0, {0: 0}, [], [0.0]
    worst = abs(label[0] - x)
    while x + c <= 1:
        a = x + c
        plan.append(a)
        v = step(v, a)
        x = k * x + (1 - k) * a
        xs.append(x)
        worst = max(worst, abs(x - label[v]))
        if v in seen:
            loop = plan[seen[v]:]
            for _ in range(math.ceil(60 / ((1 - k) * len(loop)))):
                for a in loop:
                    v = step(v, a)
                    x = k * x + (1 - k) * a
                    worst = max(worst, abs(x - label[v]))
            return worst
        seen[v] = len(plan)
    return worst


rows, broken, total = [], 0, 0
k, e = 0.9, 0.05                    # 91 nodes are needed
for trial in range(400):
    m = random.randint(2, 90)
    if trial % 2:                   # coarse grid
        label = [(v + .5) / m for v in range(m)]
        step = lambda v, a, m=m: nearest(m, k * (v + .5) / m + (1 - k) * a)
        kind = "coarse grid"
    else:                           # grid with random labels and random rounding
        label = sorted(random.random() for _ in range(m))
        table = {}
        def step(v, a, label=label, table=table):
            key = (v, a)
            if key not in table:
                y = k * label[v] + (1 - k) * a + random.uniform(-.01, .01)
                table[key] = min(range(len(label)), key=lambda u: abs(label[u] - y))
            return table[key]
        kind = "random"
    w = break_map(k, e, m, step, label)
    total += 1
    broken += w > e
    rows.append([kind, m, round(w, 6)])
save("adversary.csv", ["map", "nodes", "error_forced"], rows)
report("3 adversary", broken == total, f"{broken} of {total} maps with 2 to 90 nodes forced above eps={e}")

# 4. Corner covering (proof of the lower bound) on the real grid map.
rows, ok = [], True
for k, e in [(0.9, 0.05), (0.8, 0.04)]:
    m = nodes_1d(k, e)
    acts = [j / 1000 for j in range(1001)]
    nxt = [[nearest(m, k * (v + .5) / m + (1 - k) * a + 1e-12) for a in acts] for v in range(m)]
    lo, hi = [math.inf] * m, [-math.inf] * m
    lo[0] = hi[0] = 0.0
    changed = True
    while changed:
        changed = False
        for v in range(m):
            if lo[v] == math.inf:
                continue
            for a, w in zip(acts, nxt[v]):
                l, h = k * lo[v] + (1 - k) * a, k * hi[v] + (1 - k) * a
                if l < lo[w] - 1e-10:
                    lo[w], changed = l, True
                if h > hi[w] + 1e-10:
                    hi[w], changed = h, True
    half = max(h - l for l, h in zip(lo, hi)) / 2
    for d in (1, 2, 3):
        delta = 2 * d * half * 1.001
        eta = delta * (1 - k) / k
        gap = max(min((x - l for l, h in zip(lo, hi) if l <= x <= h), default=9)
                  for x in (0.001 + (0.999 - delta) * i / 3000 for i in range(3001)))
        ok &= gap < eta and half <= e + 1e-9
        rows.append([d, k, e, round(gap, 5), round(eta, 5), round(((1 - delta) / eta) ** d, 1), m ** d])
save("corners.csv", ["d", "kappa", "eps", "largest_gap", "eta", "lower_bound", "grid_nodes"], rows)
report("4 corners", ok, f"largest gap below eta in all {len(rows)} cases")

# 5. Replanning every H steps: grid map error, and the averaged corner covering, one dimension.
rows, ok = [], True
for k, e, H in [(0.95, 0.02, 10), (0.95, 0.02, 40), (0.99, 0.02, 60)]:
    m = nodes_1d(k, e, H)
    acts = [j / 400 for j in range(401)]
    nxt = [[nearest(m, k * (v + .5) / m + (1 - k) * a + 1e-12) for a in acts] for v in range(m)]
    lo, hi = [v / m for v in range(m)], [(v + 1) / m for v in range(m)]
    worst, layers = max(hi[v] - lo[v] for v in range(m)) / 2, []
    n = 4000
    delta = 4 * e / (1 - k ** H)
    eta = delta * (1 - k) / k
    pts = [(1 - delta) * i / n for i in range(n + 1)]
    for t in range(H):
        cov = [False] * (n + 1)
        for l, h in zip(lo, hi):
            if l < math.inf:
                a0 = max(0, math.ceil(l / (1 - delta) * n - 1e-9))
                for i in range(a0, n + 1):
                    if pts[i] - l >= eta or pts[i] > h:
                        break
                    cov[i] = True
        layers.append(sum(cov) / len(cov))
        nl, nh = [math.inf] * m, [-math.inf] * m
        for v in range(m):
            if lo[v] < math.inf:
                for a, w in zip(acts, nxt[v]):
                    nl[w] = min(nl[w], k * lo[v] + (1 - k) * a)
                    nh[w] = max(nh[w], k * hi[v] + (1 - k) * a)
        lo, hi = nl, nh
        worst = max(worst, max(max(h - (v + .5) / m, (v + .5) / m - l)
                               for v, (l, h) in enumerate(zip(lo, hi)) if l < math.inf))
    ws = [k ** (H - 1 - t) for t in range(H)]
    avg = sum(w * c for w, c in zip(ws, layers)) / sum(ws)
    ok &= worst <= e + 1e-9 and avg >= 0.5
    rows.append([k, e, H, m, round(worst, 6), round(avg, 4)])
save("replanning.csv", ["kappa", "eps", "H", "nodes", "worst_error", "covered_share"], rows)
report("5 replanning", ok, "; ".join(f"kappa={r[0]}, H={r[2]}: {r[3]} nodes, error {r[4]:.4f}, covered share {r[5]:.2f}" for r in rows))

# 6. Two actions with fast forgetting: end states of n-step plans stay apart (exact).
rows, ok = [], True
for k in (F(3, 10), F(1, 2)):
    for n in range(1, 11):
        p = sorted(sum((1 - k) * k ** i * a for i, a in enumerate(w)) for w in itertools.product((0, 1), repeat=n))
        gap = min(b - a for a, b in zip(p, p[1:]))
        ok &= gap == (1 - k) * k ** (n - 1)
        rows.append([float(k), n, len(p), float(gap)])
save("few_actions.csv", ["kappa", "n", "plans", "smallest_gap"], rows)
report("6 few actions", ok, "smallest gap equals (1-kappa)*kappa^(n-1) for n=1..10")

# 7. The numbers in the tables of the paper.
rows = []
for d, k, e in [(2, .9, .01), (4, .9, .01), (4, .99, .01)]:
    rows.append(["any length", d, k, e, "", f"{(k*(1-2*d*e)/(2*d*e*(1-k)))**d:.4g}", f"{nodes_1d(k, e)**d:.4g}"])
d, k, e = 2, .99, .01
for H in (1, 10, 50, 100, 500):
    g = 1 - k ** H
    low = (1 / (2 * e)) ** d
    if g > 4 * d * e:
        low = max(low, .5 * (k * (g - 4 * d * e) / (4 * d * e * (1 - k))) ** d)
    rows.append(["replan", d, k, e, H, f"{low:.4g}", f"{nodes_1d(k, e, H)**d:.4g}"])
rows.append(["any length", d, k, e, "", f"{(k*(1-2*d*e)/(2*d*e*(1-k)))**d:.4g}", f"{nodes_1d(k, e)**d:.4g}"])
save("tables.csv", ["kind", "d", "kappa", "eps", "H", "at_least", "at_most"], rows)
for r in rows:
    print("   ", *r)

# 8. The reduction from approximate counting, replayed on the grid map. Fractions; the state is rounded at 40 digits.
rows, ok = [], True
for k, e, d, H in [(F(99, 100), F(1, 1000), 1, None), (F(99, 100), F(1, 5000), 2, None),
                   (F(199, 200), F(1, 4000), 1, 40), (F(9, 10), F(1, 100), 1, None)]:
    n = int(1 / (1 - k)) if H is None else min(H, int(1 / (1 - k)))
    ok &= 28 * d * d * e <= (1 - k) * n
    U = 12 * d * d * e / ((1 - k) * n)
    W = (1 - k) * n * U
    m = math.ceil(1 / (2 * e * (1 - k)))
    cell = lambda y: min(m - 1, int(y * m))
    worst = F(0)
    for trial in range(40 if n < 50 else 12):
        b = [F(random.randint(1, 500), 1000) for _ in range(d)]
        x, q, count = b[:], [(cell(y) + F(1, 2)) / m for y in b], [0] * d
        for j in range(1, n + 1):
            z = trial % (d + 1) if trial < 4 else random.randint(0, d)
            a = [b[i] + (k ** j * U if z == i else 0) for i in range(d)]
            ok &= max(a) <= 1
            q = [(cell(k * q[i] + (1 - k) * a[i]) + F(1, 2)) / m for i in range(d)]
            x = [k * F(x[i]).limit_denominator(10 ** 40) + (1 - k) * a[i] for i in range(d)]
            if z < d:
                count[z] += 1
            ok &= all(b[i] - F(1, 10 ** 30) <= x[i] < b[i] + W for i in range(d))
        for i in range(d):
            ok &= abs(x[i] - b[i] - (1 - k) * k ** n * U * count[i]) < F(1, 10 ** 30)
            worst = max(worst, abs((q[i] - b[i]) / ((1 - k) * k ** n * U) - count[i]))
    limit = F(n, 3 * d * d)
    ok &= worst <= limit
    rows.append([float(k), float(e), d, H or "", n, round(float(worst), 3), round(float(limit), 3)])
save("counting.csv", ["kappa", "eps", "d", "H", "symbols", "worst_count_error", "allowed"], rows)
report("8 counting", ok, "; ".join(f"n={r[4]}, d={r[2]}: count error {r[5]} <= {r[6]}" for r in rows))

# 9. Finitely many actions: rounding every action to a net moves the state by at most (1-kappa^t) r.
rows, ok = [], True
for k, r0 in [(0.9, 0.05), (0.99, 0.01), (0.5, 0.1)]:
    pts, worst = math.ceil(1 / (2 * r0)), 0.0
    for trial in range(200):
        x = y = random.random()
        for t in range(1, 301):
            a = random.random() if trial % 2 else 0.0      # 0 is as far from the net as possible
            u = nearest(pts, a)
            x, y = k * x + (1 - k) * a, k * y + (1 - k) * (u + .5) / pts
            ok &= abs(x - y) <= (1 - k ** t) * r0 + 1e-12
            worst = max(worst, abs(x - y))
    rows.append([k, r0, pts, round(worst, 6)])
save("finite_actions.csv", ["kappa", "r", "actions", "worst_shift"], rows)
report("9 finite actions", ok, "; ".join(f"r={r[1]}: shift at most {r[3]}" for r in rows))

# 10. Limit gates: answers read off a faithful graph are correct, and the answers give the labels back.
rows, ok = [], True
for k, e in [(F(9, 10), F(1, 20)), (F(4, 5), F(1, 25)), (F(1, 2), F(1, 10))]:
    m = math.ceil(1 / (2 * e * (1 - k)))
    n = 4 * m                                   # limits tested: 0, 1/n, ..., 1
    label = [F(2 * v + 1, 2 * m) for v in range(m)]
    over = [[label[v] > F(j, n) for j in range(n + 1)] for v in range(m)]
    back = [next((F(j, n) for j in range(n + 1) if not over[v][j]), F(1)) for v in range(m)]
    ok &= back == label
    wrong = answers = 0
    worst = F(0)
    for trial in range(60):
        x, v = F(0), 0
        for _ in range(60):
            a = F(random.randint(0, 100), 100) if trial % 2 else F(int(random.random() < trial / 60))
            v = nearest(m, k * label[v] + (1 - k) * a)
            x = (k * x + (1 - k) * a).limit_denominator(10 ** 30)
            worst = max(worst, abs(back[v] - x))
            for j in range(0, n + 1, 3):
                answers += 1
                wrong += (x > F(j, n) + e and not over[v][j]) or (x < F(j, n) - e and over[v][j])
    ok &= wrong == 0 and worst <= e
    rows.append([float(k), float(e), m, answers, wrong, round(float(worst), 6)])
save("gate.csv", ["kappa", "eps", "nodes", "answers", "wrong", "worst_label_error"], rows)
report("10 gate", ok, f"{sum(r[4] for r in rows)} wrong answers in {sum(r[3] for r in rows):,}; labels recovered from the answers")

# 11. Replanning, both sides of Remark 10.
rows, ok = [], True
for k, H, e in [(F(9999, 10000), 500, F(1, 10)), (F(999, 1000), 50, F(1, 10)), (F(99, 100), 2, F(1, 20))]:
    ok &= 1 - k ** H <= e / 2                   # slow model: every action is a self-loop
    m, worst = math.ceil(1 / e), F(0)
    for i in range(401):
        x = F(i, 400)
        q = F(2 * nearest(m, x) + 1, 2 * m)
        for a in (0, 1):                        # the extreme plans; the distance is monotone in t
            worst = max(worst, abs(x - q), abs(k ** H * x + (1 - k ** H) * a - q))
    ok &= worst <= e
    rows.append(["slow model", 1, float(k), H, float(e), m, "", round(float(worst), 6), ""])
for d in (1, 2, 3, 4):                          # fine tolerance: the ratio of the bounds does not grow with H
    e = 1 / (40 * d)
    for H in (2, 5, 10, 100, 1000, 10 ** 4, 10 ** 5):
        k = 1 - 1 / H
        low = .5 * (k * (1 - k ** H - 4 * d * e) / (4 * d * e * (1 - k))) ** d
        high = math.ceil((H + 1) / (2 * e)) ** d
        ok &= high / low <= 2 * (12 * d) ** d  # for every H tested
        rows.append(["worst case", d, k, H, e, f"{high:.4g}", f"{low:.4g}", "", f"{high / low:.4g}"])
save("replanning_cases.csv", ["case", "d", "kappa", "H", "eps", "nodes_enough", "nodes_needed", "worst_error", "ratio"], rows)
report("11 replanning cases", ok, "slow models need no more than a coarse grid in 3 settings; the worst-case bounds differ by at most a factor 2(12d)^d for every H tested, from 2 to 100,000")

# 12. Without contraction: a rotation revisits a node, but the state there drifts away.
rows, ok = [], True
angle = math.acos(4 / 5)                        # not a rational multiple of pi
for e in (0.1, 0.3, 0.9):
    longest = 0
    for period in range(1, 1001):               # every eventual period up to 1000 nodes
        # one label within e of all visited points would keep them within 2e of the first
        t = next(t for t in range(1, 10 ** 7) if 2 * abs(math.sin(t * period * angle / 2)) > 2 * e + 1e-6)
        longest = max(longest, t * period)
    rows.append([e, 1000, longest])
save("rotation.csv", ["eps", "graphs_up_to_nodes", "steps_until_all_fail"], rows)
report("12 rotation", ok, "; ".join(f"eps={r[0]}: every graph with up to {r[1]} nodes fails within {r[2]:,} steps of its cycle" for r in rows))

# 13. Planning on the graph: search decides the gap problem (Section 2), one dimension, few actions.
rows, ok = [], True
for k, e, acts in [(0.4, 0.01, (0, 1)), (0.3, 0.005, (0, .5, 1)), (0.8, 0.01, (0, .1, .4)), (0.9, 0.02, (0, .3, 1))]:
    m = nodes_1d(k, e)
    label = [(v + .5) / m for v in range(m)]
    path, queue = {0: []}, [0]
    for v in queue:                             # breadth-first search from the root
        for a in acts:
            w = nearest(m, k * label[v] + (1 - k) * a)
            if w not in path:
                path[w] = path[v] + [a]
                queue.append(w)
    ends = {}
    for v, plan in path.items():
        x = 0.0
        for a in plan:
            x = k * x + (1 - k) * a
        ends[v] = x
    states = []                                 # true states met by random plans
    for _ in range(300):
        x = 0.0
        for _ in range(60):
            x = k * x + (1 - k) * random.choice(acts)
            states.append(x)
    found = missed = far = 0
    for _ in range(400):
        lo_g = random.random()
        hi_g = min(1, lo_g + random.random() * .02)
        dist = lambda y: max(0, lo_g - y, y - hi_g)
        hits = [v for v in path if dist(label[v]) <= e + 1e-12]
        found += bool(hits)
        far += any(dist(ends[v]) > 2 * e + 1e-9 for v in hits)
        missed += not hits and any(dist(x) == 0 for x in states)
    ok &= far == 0 and missed == 0
    rows.append([k, e, len(acts), m, len(path), 400, found, far, missed])
save("search.csv", ["kappa", "eps", "actions", "nodes", "reached_nodes", "goals", "plans_found", "plans_ending_too_far", "goals_missed"], rows)
report("13 search", ok, f"{sum(r[5] for r in rows)} goals, a plan found for {sum(r[6] for r in rows)}: {sum(r[7] for r in rows)} plans end more than 2 eps away, {sum(r[8] for r in rows)} reachable goals missed")

lines.append("ALL CHECKS PASSED" if not failures else f"FAILED: {failures}")
print(lines[-1])
(DATA / "output.txt").write_text("\n".join(lines) + "\n")
raise SystemExit(bool(failures))
