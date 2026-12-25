"""Checks for "How Far Ahead Should a World Model Imagine?
Planning Horizons at the Contraction Threshold".

Python 3.8+, standard library only.  Usage:  python3 code/check.py
All checks use exact fractions, except the Euclidean run in check 3 and all of
check 6, which use floating point.  Results are written to data/.  Exit code 0 means every check passed.
These checks test the construction on finite cases; they are not a proof.
"""
import csv, itertools, math, random, sys
from fractions import Fraction as F
from pathlib import Path

SEED, B = 20261225, 4                      # digits 1..3 in base 4 for letters a, b, c
DATA = Path(__file__).resolve().parent.parent / "data"
DIGIT = {"a": 1, "b": 2, "c": 3}
code = lambda w: sum((F(DIGIT[c], B ** (i + 1)) for i, c in enumerate(w)), F(0))
shrink_by = lambda n: F(1, B ** n)

# ---- the actions; a state is (a, s, x, y, z) ----
RESET = (F(0), F(0), F(0), F(1), F(0))

def start(tile, p):
    u, v = tile
    return (p[0], p[1], code(u), code(v), shrink_by(max(len(u), len(v))))

def add(tile, p):
    u, v = tile
    a, s, x, y, z = p
    return (a, s, code(u) + x * shrink_by(len(u)), code(v) + y * shrink_by(len(v)),
            z * shrink_by(max(len(u), len(v))))

def gate(p):
    return max(F(0), p[4] - abs(p[2] - p[3]))

def load(p):
    return (max(F(-1), min(F(1), p[0])), gate(p) / 2, F(0), F(1), F(0))

def rotate(p):
    a, s = p[0], p[1]
    return (F(4, 5) * a + F(3, 5) * s, F(-3, 5) * a + F(4, 5) * s) + p[2:]

def collect(p):                            # the 1-norm version needs no s: it stays 0
    return (min(F(1), p[0] + gate(p)), F(0), F(0), F(1), F(0))

def discrete(tiles):
    acts = [lambda p, t=t: start(t, p) for t in tiles] + [lambda p, t=t: add(t, p) for t in tiles]
    return acts + [load, rotate]

def soft(v, c):
    return max(F(0), v - c) - max(F(0), -v - c)

def fade(p, t):                            # t in [0, 1/2]; everything is 0 at t = 1/2
    a, s, x, y, z = p
    c = max(F(0), 4 * t - 1)
    return (soft(a, 8 * t), soft(s, 8 * t), max(F(0), x - c), max(F(0), y - c), max(F(0), z - 4 * t))

def continuous(acts, t, p):                      # one continuous action t in [0, len(acts)-1]
    k = min(math.floor(t), len(acts) - 2)
    r = t - k
    return fade(acts[k](p), r) if r <= F(1, 2) else fade(acts[k + 1](p), 1 - r)

# ---- distances, exact ----
sq2 = lambda p, q: sum((u - v) ** 2 for u, v in zip(p, q))
d1 = lambda p, q: sum(abs(u - v) for u, v in zip(p, q))

def write(name, header, rows):
    with open(DATA / name, "w", newline="") as f:
        w = csv.writer(f, lineterminator="\n"); w.writerow(header); w.writerows(rows)

def random_tiles(rng, n=3):
    word = lambda: "".join(rng.choice("abc"[:rng.choice([1, 2, 3])]) for _ in range(rng.randint(1, 3)))
    return [(word(), word()) for _ in range(n)]

def check_signal(rng):
    """1. The gate opens exactly when the two words match."""
    rows, total, matches, wrong = [], 0, 0, 0
    for k in range(300):
        tiles, n, m, w = random_tiles(rng), 0, 0, 0
        for length in range(1, 6):
            for seq in itertools.product(range(3), repeat=length):
                p = start(tiles[seq[0]], RESET)
                for i in seq[1:]:
                    p = add(tiles[i], p)
                top = "".join(tiles[i][0] for i in reversed(seq))
                bottom = "".join(tiles[i][1] for i in reversed(seq))
                n += 1; m += top == bottom; w += (gate(p) > 0) != (top == bottom)
        rows.append([k, " ".join(f"{u}/{v}" for u, v in tiles), n, m, w])
        total += n; matches += m; wrong += w
    write("signal.csv", ["tile_set", "tiles_top/bottom", "sequences", "matches", "disagreements"], rows)
    print(f"1. signal: {total} sequences, {matches} matches, {wrong} disagreements")
    return wrong == 0

def random_state(rng):
    q = lambda lo, hi: F(rng.randint(lo * 1000, hi * 1000), 1000)
    while True:
        a, s = q(-2, 2), q(-2, 2)
        if a * a + s * s <= F(5, 4):
            return (a, s, q(0, 1), q(0, 1), q(0, 1))

def check_stretch(rng, pairs=4000):
    """2. No action stretches a distance (exact comparison)."""
    tiles, worst, bad = [("a", "ab"), ("bc", "c")], {}, 0
    acts = discrete(tiles)
    names = ["start1", "start2", "add1", "add2", "load", "rotate"]
    for _ in range(pairs):
        p, q = random_state(rng), random_state(rng)
        if rng.random() < .5:              # half the pairs are close together
            q = tuple(u + (v - u) / 100 for u, v in zip(p, q))
        if p == q: continue
        jobs = [(n, f, sq2, True) for n, f in zip(names, acts)]
        t = F(rng.randint(0, 5000), 1000)
        jobs.append(("continuous", lambda s: continuous(acts, t, s), sq2, True))
        jobs += [(n + " (1-norm)", f, d1, False) for n, f in zip(names[:4], acts)]
        p1, q1 = (p[0], F(0)) + p[2:], (q[0], F(0)) + q[2:]
        jobs.append(("collect (1-norm)", collect, d1, False))
        for name, f, dist, squared in jobs:
            u, v = (p1, q1) if "1-norm" in name else (p, q)
            if u == v: continue
            before, after = dist(u, v), dist(f(u), f(v))
            bad += after > before
            r = float(after / before) ** (.5 if squared else 1)
            worst[name] = max(worst.get(name, 0), r)
    write("lipschitz.csv", ["action", "pairs", "largest_ratio", "violations_all_actions"],
          [[n, pairs, f"{r:.6f}", bad] for n, r in worst.items()])
    print(f"2. stretch: {pairs} pairs per action, {bad} violations, largest ratio {max(worst.values()):.6f}")
    return bad == 0

def check_solvable():
    """3. Tiles a/ab, bc/c are solvable, and the plan of the proof reaches a >= 3/4."""
    tiles, goal = [("a", "ab"), ("bc", "c")], F(3, 4)
    p, rounds = RESET, 0
    while p[0] < goal:                     # 1-norm, exact
        p = collect(add(tiles[0], start(tiles[1], p))); rounds += 1
    signal = float(load(add(tiles[0], start(tiles[1], RESET)))[1])
    alpha, m = math.atan2(3, 4), 1         # Euclidean, floating point
    while not 0 < (m * alpha) % (2 * math.pi) < signal: m += 1
    theta, a, n, trace = (m * alpha) % (2 * math.pi), 0.0, 0, []
    while a < .75 and n < 10 ** 7:
        if n % 5000 == 0: trace.append([n, f"{a:.9f}"])
        a = math.cos(theta) * min(a, 1.0) + math.sin(theta) * signal; n += 1
    trace.append([n, f"{a:.9f}"])
    write("solvable_run.csv", ["round", "a"], trace)
    write("solvable_summary.csv", ["version", "rounds", "actions", "final_a"],
          [["1-norm (exact)", rounds, 3 * rounds, float(p[0])],
           ["Euclidean (floating point)", n, n * (m + 3), a]])
    print(f"3. solvable: 1-norm {rounds} rounds, {3 * rounds} actions; "
          f"Euclidean {n} rounds of {m} rotations, {n * (m + 3)} actions, final a = {a:.6f}")
    return p[0] >= goal and a >= .75

def check_unsolvable(rng, plans=200, steps=200):
    """4. Unsolvable tiles (bottom always longer): a and s stay exactly 0."""
    rows, bad = [], 0
    for k in range(plans):
        tiles = []
        while len(tiles) < 3:
            t = random_tiles(rng, 1)[0]
            if len(t[0]) < len(t[1]): tiles.append(t)
        acts = discrete(tiles)
        for kind in ("discrete", "continuous", "1-norm"):
            p, leaks = RESET, 0
            for _ in range(steps):
                if max(v.denominator for v in p) > B ** 60: p = start(rng.choice(tiles), p)
                if kind == "discrete": p = rng.choice(acts)(p)
                elif kind == "1-norm": p = rng.choice(acts[:6] + [collect])(p)
                else:
                    t = F(rng.randint(0, 70), 10) if rng.random() < .5 else \
                        min(F(7), rng.randint(0, 7) + F(rng.randint(0, 9), 1000))
                    p = continuous(acts, t, p)
                leaks += p[0] != 0 or p[1] != 0
            bad += leaks
            rows.append([k, " ".join(f"{u}/{v}" for u, v in tiles), kind, steps, leaks])
    write("unsolvable.csv", ["plan", "tiles_top/bottom", "actions", "steps", "steps_with_nonzero_a_or_s"], rows)
    print(f"4. unsolvable: {len(rows)} random plans of {steps} steps, {bad} steps with a or s nonzero")
    return bad == 0

def rotate_reset(p):                       # Section 5: Rotate that also resets x, y, z
    return rotate(p)[:2] + (F(0), F(1), F(0))

def check_no_isometry(rng, pairs=4000, plans=200, steps=200):
    """5. With the resetting Rotate, no action stretches, none is an isometry, and the proof still works."""
    tiles = [("a", "ab"), ("bc", "c")]
    names = ["start1", "start2", "add1", "add2", "load", "rotate_reset"]
    acts = discrete(tiles)[:-1] + [rotate_reset]
    longer, shorter = [0] * 6, [0] * 6
    for _ in range(pairs):
        p, q = random_state(rng), random_state(rng)
        before = sq2(p, q)
        for i, f in enumerate(acts):
            after = sq2(f(p), f(q))
            longer[i] += after > before; shorter[i] += after < before
    p = q = RESET                          # solvable plan: both versions of Rotate agree
    same = True
    for _ in range(5):
        p, q = [load(add(tiles[0], start(tiles[1], v))) for v in (p, q)]
        for _ in range(5):
            p, q = rotate(p), rotate_reset(q); same &= p == q
    leaks = 0                              # unsolvable tiles: a and s stay exactly 0
    for _ in range(plans):
        bad_tiles = []
        while len(bad_tiles) < 3:
            t = random_tiles(rng, 1)[0]
            if len(t[0]) < len(t[1]): bad_tiles.append(t)
        moves, v = discrete(bad_tiles)[:-1] + [rotate_reset], RESET
        for _ in range(steps):
            if max(c.denominator for c in v) > B ** 60: v = start(rng.choice(bad_tiles), v)
            v = rng.choice(moves)(v); leaks += v[0] != 0 or v[1] != 0
    write("no_isometry.csv", ["action", "pairs", "pairs_stretched", "pairs_shortened"],
          [[n, pairs, l, k] for n, l, k in zip(names, longer, shorter)])
    print(f"5. no isometry: {sum(longer)} pairs stretched, every action shortens at least {min(shorter)} of {pairs} pairs, "
          f"solvable plan unchanged: {same}, {leaks} steps with a or s nonzero in {plans} unsolvable plans")
    return sum(longer) == 0 and min(shorter) > 0 and same and leaks == 0

def check_square_roots(rng, cases=20000, tol=1e-9):
    """6. Square roots of probabilities make Markov steps and measure-many steps nonexpansive (floating point)."""
    norm = lambda v: math.sqrt(sum(c * c for c in v))
    dist = lambda u, v: norm([a - b for a, b in zip(u, v)])
    def ball(n, positive):                 # a point of the unit ball; positive[i]: coordinate i is >= 0
        v = [rng.gauss(0, 1) for _ in range(n)]
        v = [abs(c) if k else c for c, k in zip(v, positive)]
        size = rng.random() / norm(v)
        return [c * size for c in v]
    def near(p, q):                        # half the pairs are close together
        return [a + (b - a) / 100 for a, b in zip(p, q)] if rng.random() < .5 else q
    worst, bad, drift = {"Markov step": 0.0, "measure-many step": 0.0}, 0, 0.0
    for _ in range(cases):
        n = rng.randint(2, 5)
        M = []
        for _ in range(n):
            row = [rng.random() ** 6 for _ in range(n)]; M.append([c / sum(row) for c in row])
        g = lambda v: [math.sqrt(sum(v[i] ** 2 * M[i][j] for i in range(n))) for j in range(n)]
        p = ball(n, [True] * n); q = near(p, ball(n, [True] * n))
        drift = max(drift, abs(norm(g(p)) - norm(p)))
        jobs = [("Markov step", p, q, g(p), g(q))]
        # psi has 5 real coordinates: 0-2 nonhalting, 3 accepting, 4 rejecting; V is a product of reflections
        mirrors = [ball(5, [False] * 5) for _ in range(5)]
        def V(v):
            for h in mirrors:
                c = 2 * sum(a * b for a, b in zip(h, v)) / sum(a * a for a in h)
                v = [a - c * b for a, b in zip(v, h)]
            return v
        def letter(state):                 # state = (psi_0, psi_1, psi_2, b)
            w = V(state[:3] + [0.0, 0.0]); return w[:3] + [math.hypot(state[3], w[3])]
        p = ball(4, [False] * 3 + [True]); q = near(p, ball(4, [False] * 3 + [True]))
        jobs.append(("measure-many step", p, q, letter(p), letter(q)))
        for name, u, v, fu, fv in jobs:
            before, after = dist(u, v), dist(fu, fv)
            bad += after > before + tol; worst[name] = max(worst[name], after / before)
    write("square_roots.csv", ["map", "cases", "largest_ratio"], [[k, cases, f"{v:.6f}"] for k, v in worst.items()])
    print(f"6. square roots: {cases} cases of each kind, {bad} violations, largest ratio {max(worst.values()):.6f}, "
          f"largest change of norm in a Markov step {drift:.1e}")
    return bad == 0 and drift < tol

if __name__ == "__main__":
    DATA.mkdir(exist_ok=True)
    rng = random.Random(SEED)
    ok = [check_signal(rng), check_stretch(rng), check_solvable(), check_unsolvable(rng),
          check_no_isometry(random.Random(SEED + 1)), check_square_roots(random.Random(SEED + 2))]
    print("ALL CHECKS PASSED" if all(ok) else "SOME CHECK FAILED")
    sys.exit(not all(ok))
