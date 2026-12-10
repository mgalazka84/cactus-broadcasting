"""Finite tests for the local deadline lemmas. Run with Python 3.10+.

All arithmetic is integral or rational. This tests the exchange and rounding
steps separately. It is not an implementation of a general LP solver.
"""
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random


def check_prefix():
    """Check Figure 2 using the same grid as the dyadic tests."""
    D, q, t = 2, 2, 940
    r = (3*q-1).bit_length()
    M = 1 << r
    K = 2*D*M*(r+1)**2
    width = K // M
    assert (K, M, width) == (512, 8, 64)
    end = K + ((t-K+width-1)//width)*width
    assert end == 960 and end-t == 20
    # Decompose the first seven cells into aligned dyadic intervals.
    start, intervals = K, []
    for level in range(r, -1, -1):
        size = width << level
        if start + size <= end:
            assert (start-K) % size == 0
            intervals.append((start, start+size))
            start += size
    assert intervals == [(512, 768), (768, 896), (896, 960)]
    assert start == end and q*3*(end-t) <= t
    print("Figure 2: grid endpoint 960 and dyadic cover 4 + 2 + 1 checked.")


def obstruction():
    menus = [((1, 3), (2, 2)), ((1, 6), (3, 4)), ((4, 6), (5, 5))]
    def fits(parts, scale):
        return all(i <= d*scale for i, d in
                   enumerate(sorted(x for a in parts for x in a), 1))
    assert fits([a for g in menus for a in g], 2)
    assert not any(fits(a, 1) for a in product(*menus))
    assert min(max(F(i, d) for i, d in enumerate(sorted(x for a in c for x in a), 1))
               for c in product(*menus)) == F(6, 5)
    print("Three-menu example: fractional load exact, best integral stretch 6/5.")


def exchange():
    # Deliberately small grid so that many equal types are present. Include
    # ties, domination, different option lengths and deadlines past the cutoff.
    grid = [1, 2, 4, 6]
    K, L, D = 2, grid[-1], 2
    def sig(a):
        return tuple(sorted([bisect_left(grid, t) for t in a] + [len(grid)]*(D-len(a))))
    def dominates(a, b):
        return all(x >= y for x, y in zip(sig(a), sig(b)))
    def typ(g):
        return tuple(sorted({sig(a) for a in g
                             if not any(dominates(b, a) and sig(a) != sig(b) for b in g)}))
    menus = [
        ((1, 4), (5, 12), (5, 6)), ((1, 3), (6, 9)), ((1, 3), (6, 10)),
        ((2, 5), (4, 9), (4, 12)), ((2, 6), (4, 7)), ((2, 6), (3,)),
        ((2,), (5, 6)), ((2, 9), (6, 6)), ((2,), (6, 5), (1, 7))]
    count = switches = past = 0
    for sub in combinations_with_replacement(range(len(menus)), 4):
        groups = [menus[i] for i in sub]
        classes = defaultdict(list)
        for i, g in enumerate(groups):
            classes[typ(g)].append(i)
        for a in product(*groups):
            c = lambda z, t: sum(x <= t for o in z for x in o)
            if any(c(a, t) > t for t in range(1, 13)):
                continue
            count += 1
            b = list(a)
            changed = set()
            for group in classes.values():
                reps = group[:K]
                early = [i for i in group if min(a[i]) <= K]
                for i, j in zip([u for u in early if u not in reps],
                                [u for u in reps if u not in early]):
                    switches += 1
                    changed.update([i, j])
                    for u, v in [(i, j), (j, i)]:
                        b[u] = next(o for o in groups[u] if dominates(o, a[v]))
                assert all(min(b[u]) > K for u in group[K:])
            assert len(changed) <= 2*K
            assert all(c(b, t) <= c(a, t) for t in grid)
            assert all(c(b, t) <= c(a, t)+2*D*K for t in range(L+1, 13))
            past += any(c(b, t) > c(a, t) for t in range(L+1, 13))
    assert switches and past
    print("Exchange:", count, "feasible inputs,", switches, "swaps,", past,
          "inputs with increased load past the cutoff.")


def dependence(columns):
    # Sparse Gaussian elimination. A returned dependence has rational entries.
    basis = {}
    for j, col in enumerate(columns):
        a = {i: F(x) for i, x in col.items() if x}
        d = {j: F(1)}
        while a:
            p = min(a)
            if p not in basis:
                basis[p] = (a, d)
                break
            u, v = basis[p]
            scale = a[p]/u[p]
            for vec, pivot in [(a, u), (d, v)]:
                for r, z in pivot.items():
                    vec[r] = vec.get(r, 0) - scale*z
                    if not vec[r]:
                        del vec[r]
        if not a:
            return d
    raise AssertionError("no dependence")


def round_point(ids, cols, x, cap):
    def loads(y):
        z = Counter()
        for c, val in zip(cols, y):
            for r, a in c.items():
                z[r] += a * val
        return z
    start = loads(x)
    assert all(sum(c.values()) <= cap for c in cols)
    heavy_steps = 0
    while True:
        live = [i for i, v in enumerate(x) if 0 < v < 1]
        if not live:
            break
        mass = Counter()
        for i in live:
            mass.update(cols[i])
        heavy = {r for r in mass if mass[r] > 2*cap}
        heavy_steps += bool(heavy)
        # Use one separate row per group and one per heavy dyadic interval.
        equations = []
        for i in live:
            data = {r: v for r, v in cols[i].items() if r in heavy}
            data[(-1, ids[i], 0)] = 1
            equations.append(data)
        d = {live[i]: v for i, v in dependence(equations).items()}
        step = min((1-x[i])/v if v > 0 else -x[i]/v for i, v in d.items())
        for i, v in d.items():
            x[i] += step*v
            assert 0 <= x[i] <= 1
    end = loads(x)
    assert all(abs(end[r]-start[r]) <= 2*cap for r in start)
    assert all(sum(x[i] for i, g in enumerate(ids) if g == u) == 1 for u in set(ids))
    return heavy_steps


def dyadic():
    random = Random(40840)
    count = heavy = 0
    for D, q in product([2, 3, 4], [1, 2, 3, 5, 8]):
        r = (3*q-1).bit_length()
        M = 1 << r
        K = 2*D*M*(r+1)**2
        H = (6*D*q-1).bit_length()
        L = K << H
        c = D*(r+1)
        for h in range(H+6):
            width = (K << h)//M
            for j in range(1, M+1):
                u = (K << h)+j*width
                t = u-width+1
                err = (u-t) + (2*D*K if u > L else 0) + 2*c*(h+r+1)
                assert q*err <= t
        for trial in range(10):
            ids, cols, weights, pairs = [], [], [], []
            for group in range(26):
                for alt in range(2):
                    ids.append(group)
                    weights.append(F(1, 2))
                    col, jobs = Counter(), []
                    for k in range(random.randint(1, D)):
                        h = random.choice([0, 0, 0, 1, H, H+1])
                        width = (K << h)//M
                        slot = random.randrange(M)
                        jobs.append((K << h) + slot*width + random.randint(1, width))
                        for depth in range(r+1):
                            col[h, depth, slot >> depth] += 1
                    cols.append(col)
                    pairs.append(jobs)
            # K fixed singleton jobs fill the first K deadlines. Every later
            # fractional load passes the grid endpoint bounds, including q=1.
            load = Counter()
            for w, jobs in zip(weights, pairs):
                for t in jobs:
                    h = ((t-1)//K).bit_length()-1
                    width = (K << h)//M
                    load[((t+width-1)//width)*width] += w
            current = K
            for u in sorted(load):
                current += load[u]
                assert current <= u
            heavy += round_point(ids, cols, weights, c)
            jobs = sorted(t for z, a in zip(weights, pairs) if z for t in a)
            assert all(q*(K+j) <= (q+1)*d for j, d in enumerate(jobs, 1))
            count += 1
    assert heavy > 0
    print("Dyadic rounding:", count, "rational trials,", heavy, "steps with protected rows.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_prefix()
    obstruction()
    exchange()
    dyadic()
    print("All assertions passed.")
