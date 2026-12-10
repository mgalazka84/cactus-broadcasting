"""Exhaustive finite checks for the block reports and the label argument.

Standard library only. Run: python check_cacti.py 8
This checks two exhaustive local rules, not the asymptotic rounding routine.
Use Python 3.10+ with assertions enabled.
"""
from functools import lru_cache
from itertools import permutations, product, chain
from sys import argv


def edges(blocks):
    for b in blocks:
        yield from zip(b, b[1:])
        if len(b) > 2:
            yield b[-1], b[0]


def canonical(n, blocks):
    # Degree classes occur in a fixed order. Try every ordering inside each.
    deg = [0] * n
    es = list(edges(blocks))
    for x, y in es:
        deg[x] += 1
        deg[y] += 1
    classes = [[v for v in range(n) if deg[v] == d] for d in sorted(set(deg))]
    best = None
    for parts in product(*(permutations(c) for c in classes)):
        idx = {x: i for i, x in enumerate(chain.from_iterable(parts))}
        key = sum(1 << (n * min(idx[u], idx[v]) + max(idx[u], idx[v])) for u, v in es)
        best = key if best is None else min(best, key)
    return best


def generate(limit):
    # Delete a leaf block, retaining its cut vertex, for the reverse induction.
    levels = {1: [()]}
    yield 1, levels[1]
    for n in range(2, limit + 1):
        found = {}
        for m in range(1, n):
            for smaller in levels[m]:
                for anchor in range(m):
                    blocks = smaller + ((anchor,) + tuple(range(m, n)),)
                    found.setdefault(canonical(n, blocks), blocks)
        levels[n] = list(found.values())
        yield n, levels[n]


def round_optima(n, es):
    # Independent recurrence on informed sets. Only vertices informed BEFORE
    # the round can send. A new target may be used at most once in a round.
    adj = [0] * n
    for x, y in es:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    full = (1 << n) - 1
    opt = [0] * (full + 1)
    for mask in range(full - 1, 0, -1):
        reached = {mask}
        for u in range(n):
            if mask >> u & 1:
                add = set()
                for z in reached:
                    candidates = adj[u] & ~z
                    while candidates:
                        bit = candidates & -candidates
                        candidates -= bit
                        add.add(z | bit)
                reached.update(add)
        opt[mask] = 1 + min(opt[z] for z in reached if z != mask)
    return opt


def root_blocks(n, blocks):
    child = [[] for _ in range(n)]
    pending, seen = [0], set()
    while pending:
        v = pending.pop()
        for b in blocks:
            if b not in seen and v in b:
                seen.add(b)
                i = b.index(v)
                r = b[i:] + b[:i]
                child[v].append(r)
                pending.extend(r[1:])
    assert len(seen) == len(blocks)
    return child


def test_labels(n, child, sources, horizon, num, den):
    """Return a witness list (u, v, difference) or None.

    For an edge uv the sign is +1 if u calls v, -1 if v calls u, else 0.
    The time labels are implicit in the table indices. Keep one witness
    for each boundary report. Rooting the incidence tree at 0 need
    not agree with the direction of transmission.
    """
    def times(v):
        return (0,) if sources >> v & 1 else range(1, horizon + 1)

    def step(x, y, a, b):
        yield 0, ()
        if a < b:
            yield 1, ((x, y, b - a),)
        if a > b:
            yield -1, ((y, x, a - b),)

    @lru_cache(None)
    def join(v, a, inc, deadlines):
        need = 0 if sources >> v & 1 else 1
        if inc > need:
            return None
        options = [menu(b, a) for b in child[v]]
        for items in product(*(d.items() for d in options)):
            if inc + sum(k[0] for k, w in items) != need:
                continue
            ds = sorted(deadlines + tuple(z for k, w in items for z in k[1]))
            if all(den * i <= num * d for i, d in enumerate(ds, 1)):
                return tuple(e for k, witness in items for e in witness)
        return None

    @lru_cache(None)
    def menu(b, a):
        v, w = b[:2]
        answer = {}
        if len(b) == 2:
            for t in times(w):
                for sign, call in step(v, w, a, t):
                    below = join(w, t, int(sign == 1), (a-t,) if sign == -1 else ())
                    if below is not None:
                        answer.setdefault((int(sign == -1), (t-a,) if sign == 1 else ()),
                                          call + below)
            return answer
        # Carry the first edge's contribution and the unclosed last vertex.
        states = {}
        for t in times(w):
            for s, call in step(v, w, a, t):
                first = (int(s == -1), (t-a,) if s == 1 else ())
                states[first, t, int(s == 1), (a-t,) if s == -1 else ()] = call
        for j in range(1, len(b)):
            x, y = b[j], b[(j+1) % len(b)]
            new = {}
            for (first, t, inc, ds), path in states.items():
                for z in ((a,) if y == v else times(y)):
                    for s, call in step(x, y, t, z):
                        local = tuple(sorted(ds + ((z-t,) if s == 1 else ())))
                        extra = join(x, t, inc + int(s == -1), local)
                        if extra is None:
                            continue
                        right = (int(s == 1), (t-z,) if s == -1 else ())
                        out = path + call + extra
                        if y == v:
                            key = (first[0]+right[0], tuple(sorted(first[1]+right[1])))
                            if key[0] <= 1:
                                answer.setdefault(key, out)
                        else:
                            new.setdefault((first, z, *right), out)
            states = new
        return answer

    for t in times(0):
        witness = join(0, t, 0, ())
        if witness is not None:
            return witness
    return None


def replay(n, es, mask, witness, num, den, trace=None):
    calls = [[] for _ in range(n)]
    target = set()
    for u, v, d in witness:
        assert (u, v) in es or (v, u) in es
        assert v not in target and not (mask >> v & 1)
        target.add(v)
        calls[u].append((d, v))
    assert len(target) + mask.bit_count() == n
    for row in calls:
        row.sort()
        assert all(den * i <= num * d for i, (d, v) in enumerate(row, 1))
    informed = {v: 0 for v in range(n) if mask >> v & 1}
    for r in range(1, n + 1):
        if len(informed) == n:
            return r - 1
        new = set()
        for u, t in informed.items():
            if r - t <= len(calls[u]):
                v = calls[u][r-t-1][1]
                assert v not in informed and v not in new
                new.add(v)
                if trace is not None:
                    trace.append((r, u, v))
        assert new
        informed.update({v: r for v in new})
    raise AssertionError("round simulation did not terminate")


def check_examples():
    """Replay the two displayed broadcasts, computing deadlines from labels."""
    # Figure 1. Indices denote s, a1, a2, b1, b2 and b3 in this order.
    s, a1, a2, b1, b2, b3 = range(6)
    es = set(edges(((s, a1, a2), (s, b1, b2, b3))))
    tau = [0, 2, 3, 1, 3, 3]
    arcs = [(s, b1), (s, a1), (s, b3), (a1, a2), (b1, b2)]
    wit = [(x, y, tau[y]-tau[x]) for x, y in arcs]
    trace = []
    assert replay(6, es, 1 << s, wit, 1, 1, trace) == 3
    assert round_optima(6, es)[1 << s] == 3
    assert sorted(trace) == sorted([(1, s, b1), (2, s, a1), (2, b1, b2),
                                   (3, s, b3), (3, a1, a2)])
    assert tau[b2] == 3 and (2, b1, b2) in trace

    # Figure 3. Root z is separated from x by a bridge.
    z, x, s1, a, b, s2, c = range(7)
    blocks = ((z, x), (x, s1, a), (x, b, s2, c))
    es = set(edges(blocks))
    tau = [3, 1, 0, 2, 2, 0, 1]
    arcs = [(s1, x), (s1, a), (x, b), (s2, c), (x, z)]
    wit = [(u, v, tau[v]-tau[u]) for u, v in arcs]
    reports = []
    for block in blocks:
        inc = sum(v == x and u in block for u, v, d in wit)
        out = tuple(sorted(d for u, v, d in wit if u == x and v in block))
        reports.append((inc, out))
    assert reports == [(0, (2,)), (1, ()), (0, (1,))]
    trace = []
    mask = (1 << s1) | (1 << s2)
    assert replay(7, es, mask, wit, 1, 1, trace) == 3
    assert all(tau[v] == r for r, u, v in trace)
    print("Figures 1 and 3: schedules and block contributions checked.")


def run(limit):
    totals = [0] * 6
    print("n  graphs  source_sets  singletons  relaxed_earlier  relaxed_longer  witnesses")
    for n, graphs in generate(limit):
        row = [len(graphs), 0, 0, 0, 0, 0]
        for blocks in graphs:
            es = set(edges(blocks))
            child = root_blocks(n, blocks)
            optimum = round_optima(n, es)
            for s in range(1, 1 << n):
                row[1] += 1
                row[2] += s.bit_count() == 1
                opt = optimum[s]
                for num, den in [(1, 1), (3, 2)]:
                    # No monotonicity assumption in this scan.
                    for h in range(opt + 1):
                        wit = test_labels(n, child, s, h, num, den)
                        if wit is not None:
                            break
                    assert wit is not None, (n, blocks, s, opt, num)
                    duration = replay(n, es, s, wit, num, den)
                    assert opt <= duration and den * duration <= num * h
                    if num == den:
                        assert duration == h == opt
                    else:
                        row[3] += h < opt
                        row[4] += duration > opt
                    row[5] += 1
        print(n, *row, flush=True)
        totals = [x+y for x, y in zip(totals, row)]
    print("total", *totals)
    print("All exact optima and all reconstructed schedules checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are active.")
    limit = int(argv[1]) if len(argv) > 1 else 8
    if limit < 1:
        raise SystemExit("Choose a positive order bound.")
    check_examples()
    run(limit)
