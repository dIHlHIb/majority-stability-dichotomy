"""Finite verification from the gain-count definition. Python 3.10+, no packages."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, gcd
from time import monotonic

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def gains(x, y):
    """Utility vectors, with larger better. x challenges y."""
    return sum(a > b for a, b in zip(x, y))


def game(states, half=None):
    """Direct finite minimax. Optionally certify a symmetric two-point lottery."""
    states = set(states)
    pure = min(max(gains(x, y) for x in states) for y in states)
    if half:
        assert set(half) <= states
        hi = max(sum(gains(x, y) for y in half) for x in states)
        lo = min(sum(gains(x, y) for x in half) for y in states)
        assert hi == lo == pure
        return pure, Fraction(hi, 2)
    return pure


def pairings(left):
    """All partial matchings on a tuple of vertices."""
    if not left:
        yield ()
        return
    i, *rest = left
    yield from pairings(rest)
    for j in rest:
        for more in pairings(tuple(k for k in rest if k != j)):
            yield ((i, j),) + more


def utility(rows, matching):
    u = [0] * len(rows)
    for i, j in matching:
        assert i != j and not u[i] and not u[j]
        u[i], u[j] = rows[i][j], rows[j][i]
    return tuple(u)


def complete(prefix, suffix):
    order = list(dict.fromkeys([*prefix, *suffix]))
    return {j: len(order) - k for k, j in enumerate(order)}


def basic():
    # Two identical voters over two houses, and the two-sided analogues.
    states = house_states([{0: 2, 1: 1}]*2)
    assert game(states, [(1, 2), (2, 1)]) == (1, Fraction(1, 2))
    for same in (False, True):
        rows = [complete([2, 3] if i < 2 else [0, 1],
                         [i ^ 1] if same else []) for i in range(4)]
        profile = [utility(rows, m) for m in pairings(range(4))
                   if all(j in rows[i] for i, j in m)]
        coins = [utility(rows, [(0, j), (1, 5 - j)]) for j in (2, 3)]
        assert game(profile, coins) == (2, 1)
        rows[3] = complete([1, 0], [2] if same else [])
        assert game(utility(rows, m) for m in pairings(range(4))
                    if all(j in rows[i] for i, j in m)) == 1
    print("Pure / mixed values   1 / 1/2, 2 / 1, 2 / 1. Unit blocks OK.")


def best(rows, old):
    """Exact general matching by recurrence over subsets, skipping zero edges."""
    n = len(rows)
    edges = [[] for _ in rows]
    for i, j in combinations(range(n), 2):
        if j not in rows[i] or i not in rows[j]:
            continue
        w = int(rows[i][j] > old[i]) + int(rows[j][i] > old[j])
        if w:
            edges[i].append((j, w))
            edges[j].append((i, w))

    @lru_cache(None)
    def visit(mask):
        if not mask:
            return 0
        i = (mask & -mask).bit_length() - 1
        rem = mask ^ (1 << i)
        ans = visit(rem)
        for j, w in edges[i]:
            if rem >> j & 1:
                ans = max(ans, w + visit(rem ^ (1 << j)))
        return ans

    value = visit((1 << n) - 1)
    visit.cache_clear()
    return value


def small():
    # All weak orders (including ties and omissions)
    # on every acceptable graph up to three, then all strict orders at four.
    count = 0
    for n in range(1, 5):
        vertices = range(n)
        options = []
        for i in vertices:
            mates = [j for j in vertices if j != i]
            if n == 4:
                options.append([complete(p, []) for p in permutations(mates)])
            else:
                options.append([dict((j, w) for j, w in zip(mates, p) if w)
                                for p in product(range(n), repeat=n-1)
                                if set(p) | {0} == set(range(max(p, default=0)+1))])
        for rows in product(*options):
            if any((j in rows[i]) != (i in rows[j]) for i, j in combinations(vertices, 2)):
                continue
            states = [utility(rows, m) for m in pairings(vertices)
                      if all(j in rows[i] for i, j in m)]
            for y in states:
                assert best(rows, y) == max(gains(x, y) for x in states)
            assert game(states) <= (0 if n == 2 else 2*n//3)
            count += 1
    worst = []
    for n in range(1, 10):
        pre = [[] for i in range(n)]
        a = 0
        while n - a >= 3:
            t = 5 if n - a == 5 else 3
            for i in range(t):
                pre[a+i] = [a+(i+1) % t, a+(i-1) % t]
            a += t
        rows = [complete(pre[i], [j for j in range(n) if j != i]) for i in range(n)]
        b = min(best(rows, utility(rows, m)) for m in pairings(range(n)))
        assert b == (0 if n == 2 else 2*n//3)
        worst.append(b)
    assert count == 1339
    print("Small roommate profiles", count, "and cycle examples", worst)


def marriage(extra, ell=1):
    # Unit -x yields Q and (-P or -Q). With extra, add P.
    # Each cycle has six positions. 12,14,... are left terminals.
    n = 12 + 2*ell
    active = [[] for _ in range(n)]
    for s in range(12, n, 2):
        active[s].append(7)
        active[6].append(s+1)
        active[3].append(s)
        active[s+1].append(10)
        if extra:
            active[s].append(1)
            active[0].append(s+1)
    active[9].append(4)
    rows = []
    for i in range(n):
        a = i // 6 * 6
        own = ([a+(i+1) % 6, *active[i], a+(i-1) % 6] if i < 12
               else [*active[i], i ^ 1])
        rows.append(complete(own, reversed(range(1-i%2, n, 2))))
    return rows


def tests_marriage():
    for extra in (False, True):
        rows = marriage(extra)
        ans = 14
        for index, p in enumerate(permutations(range(1, 14, 2))):
            old = utility(rows, zip(range(0, 14, 2), p))
            # Assignment DP, including both endpoint votes in each entry.
            table = {0: 0}
            for i in range(0, 14, 2):
                nxt = {}
                for j in range(1, 14, 2):
                    bit = 1 << j
                    w = (rows[i][j] > old[i]) + (rows[j][i] > old[j])
                    for mask, s in table.items():
                        if not mask & bit:
                            t = mask | bit
                            nxt[t] = max(nxt.get(t, 0), s+w)
                table = nxt
            ans = min(ans, max(table.values()))
        assert ans == 6 + extra and index == 5039
        print("Marriage, 14 voters, b =", ans)
    # Simultaneous paths. A false Q and a false P fail both positive tests.
    rows = marriage(True, 2)
    for p, q in product((False, True), repeat=2):
        m = [(12, 13), (14, 15)]
        for start, val in ((0, p), (6, q)):
            m.extend((start+i, start+(i+(1 if val else -1)) % 6)
                     for i in (0, 2, 4))
        assert best(rows, utility(rows, m)) == 6 + (not p) + (not q) + (p and q)


def local_group():
    # Nine demand voters. 9,10,11 denote the three helpers. Supply vertices
    # contribute no votes to this test. A guaranteed baseline of 5 or 6
    # must survive even optimistic, potentially unrealizable, incumbents.
    rows = []
    for i in range(9):
        a = i // 3 * 3
        zs = [(a+3) % 9, (a+6) % 9] if i == a else []
        rows.append(complete([a+(i+1) % 3, *zs, 9, 10, 11, a+(i-1) % 3], []))
    count, low = 0, [9, 9]
    for m in pairings(range(9)):
        if not all(j in rows[i] for i, j in m):
            continue
        old = list(utility(rows, m))
        free = [i for i, x in enumerate(old) if not x]
        # Push one outside option to u, up to three more to w, rest to d.
        for u in free:
            others = set(free) - {u}
            for w in combinations(sorted(others), min(3, len(others))):
                for i in free:
                    old[i] = rows[i][9 if i == u else 10 if i in w else 11]
                for k in (0, 1):
                    both = rows + [dict.fromkeys(range(9), 0)] * (k+2)
                    score = best(both, old + [0]*(k+2))
                    low[k] = min(low[k], score)
                count += 1
    assert count == 3177 and low == [5, 6]
    print("Group lemma, optimistic profiles", count, "minima", low)


def triangles(signs, ell):
    # One variable. Each clause repeats one literal three times.
    # Index triples consecutively in the order V,W,C,D,...,F,F,F,P,Q,R,...
    def block(i):
        return list(range(3*i, 3*i+3))
    v, w = block(0), block(1)
    cd = [(block(2+2*i), block(3+2*i)) for i in range(len(signs))]
    groups = [[block(2+2*len(signs)+6*j+i) for i in range(6)] for j in range(ell)]
    t = 2 + 2*len(cd) + 6*ell
    n = 3*t
    head = [[] for i in range(n)]
    for i in range(t):
        a, b, c = block(i)
        head[a], head[b], head[c] = [b, c], [c, a], [a, b]
    # Use the prescribed witness for x=true, also as a test incumbent when false.
    match = [(v[2], v[0]), (v[1], w[0]), (w[1], w[2])]
    for i in v:
        head[i] += sum((g[-1] for g in groups), []) + w
    for sign, (c, d) in zip(signs, cd):
        lit = [v[1], v[0]] if sign else [v[2]]
        for i in range(3):
            head[c[i]][1:1] = d+lit if i < 2 else lit+d
            head[d[i]].append(c[i])
        match += [(c[2], c[0]), (c[1], d[1]), (d[2], d[0])]
    for group in groups:
        p, q, r = group[3:]
        for j, (z, a, x) in enumerate(group[:3]):
            for i in (z, a, x):
                head[i][1:1] = p+q+sum((d for c, d in cd), [])+[r[0]]
            head[z][1:1] = [group[(j+1) % 3][0], group[(j-1) % 3][0]]
            s = group[j+3]
            head[s[0]].append(x)
            match += [(z, a), (x, s[0]), (s[1], s[2])]
    rows = [complete(h, [j for j in reversed(range(n)) if j != i])
            for i, h in enumerate(head)]
    assert all(len(row) == n-1 and i not in row for i, row in enumerate(rows))
    old = utility(rows, match)
    assert all(old)
    return rows, old


def triangle_tests():
    for signs, ell, expected in [([1, 1], 1, 23), ([1, 0], 1, 24),
                                  ([1], 2, 30)]:
        rows, old = triangles(signs, ell)
        # In these specified incumbents, all possible gains are within
        # the first few ranks. Only branch on edges with at least one vote.
        got = best(rows, old)
        assert got == expected, (len(rows), got, expected)
        print("Triangle witness", len(rows), "voters, maximum challenge", got)


def house_states(rows):
    """Generate even partial assignments, 0 utility for a single."""
    def visit(i, used, state):
        if i == len(rows):
            yield state
            return
        yield from visit(i+1, used, state+(0,))
        for j, q in rows[i].items():
            if j not in used:
                yield from visit(i+1, used | {j}, state+(q,))
    return set(visit(0, set(), ()))


def inject(choices):
    """Small injectivity test via a DP on used-object sets."""
    masks = {0}
    for options in choices:
        masks = {m | (1 << j) for m in masks for j in options if not m >> j & 1}
    return bool(masks)


def cover(orders, k):
    def solve(skip, banned, promised):
        if len(skip) + len(banned) >= k or not inject(promised.values()):
            return False
        want = {}
        for i, row in enumerate(orders):
            if i in skip or i in promised:
                continue
            j = next((h for h in row if h not in banned), None)
            if j is None:
                continue
            if j in want:
                if solve(skip, banned | {j}, promised):
                    return True
                for x in (i, want[j]):
                    if solve(skip | {x}, banned, promised):
                        return True
                    above = orders[x][:orders[x].index(j)]
                    if solve(skip, banned, {**promised, x: above}):
                        return True
                return False
            want[j] = i
        return True
    return solve(set(), set(), {})


def strict_houses():
    lists = [row for size in range(4) for row in permutations(range(3), size)]
    count = 0
    for orders in combinations_with_replacement(lists, 4):
        val = game(house_states([complete(row, []) for row in orders]))
        for k in range(1, 5):
            assert cover(orders, k) == (val < k)
        count += 1
    assert count == 3876
    print("Strict house profiles up to voter order", count, "quotas 1..4")


def scarce(good, h):
    n = len(good)
    # Compute rank on every voter subset by enumerating independent subsets.
    ind = [a for k in range(h+1) for a in combinations(range(n), k)
           if inject(good[i] for i in a)]
    r = len(ind[-1])
    bases = [a for a in ind if len(a) == r]
    value = h
    for b in bases:
        for s in combinations(sorted(set(range(n))-set(b)), h-r):
            rho = max(len(a) for a in ind if set(a) <= set(s))
            value = min(value, n-h+rho)
    # Check the neighborhood condition on a fixed matched object set.
    pool = next(t for t in combinations(range(h), r)
                if inject(good[i].intersection(t) for i in bases[0]))
    uniform = all(sum(not a.isdisjoint(t) for a in good) >= n-r+k
                  for k in range(1, r+1) for t in combinations(pool, k))
    assert uniform == (len(bases) == comb(n, r))
    assert (3*value >= 2*n) == (n == 3*r and h == 2*r and uniform)
    return value


def packing():
    # In the incidence construction every object has a dedicated voter.
    # If it is empty, assigning it to that voter extends either matching.
    checked = 0
    for v in range(1, 4):
        edges = list(combinations(range(v), 2))
        for flags in product((0, 1), repeat=len(edges)):
            graph = [e for e, on in zip(edges, flags) if on]
            alpha = max(sum(x) for x in product((0, 1), repeat=v)
                        if not any(x[i] and x[j] for i, j in graph))
            for tied in (False, True):
                rows = [{i: 1} for i in range(v)]
                for obj, (i, j) in enumerate(graph, v):
                    top = 1 if tied else 2
                    rows += [{obj: 1}, {obj: 1}, {obj: top, i: 1}, {obj: top, j: 1}]
                pool = [[i for i, row in enumerate(rows) if obj in row]
                        for obj in range(v+len(graph))]
                states = set()
                for recipients in product(*pool):
                    if len(set(recipients)) != len(pool):
                        continue
                    state = [0]*len(rows)
                    for obj, voter in enumerate(recipients):
                        state[voter] = rows[voter][obj]
                    states.add(tuple(state))
                assert game(states) == v+len(graph)-alpha
                checked += 1
    print("Incidence examples, strict and tied", checked)


def scarcity_tests():
    count = 0
    for h, n in [(0, 1), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5)]:
        # Nonempty top set if h>0. The all-good row includes a single tie.
        options = [set(t) for k in range(int(h > 0), h+1)
                   for t in combinations(range(h), k)]
        for good in combinations_with_replacement(options, n):
            rows = [{j: 1+int(j in a) for j in range(h)} for a in good]
            assert game(house_states(rows)) == scarce(good, h)
            count += 1
    for good, expected in [([{0}]*3+[{1}]*3, 3), ([{0, 1}]*6, 4)]:
        rows = [{j: 1+int(j in a) for j in range(4)} for a in good]
        assert game(house_states(rows)) == scarce(good, 4) == expected
    # A basis extension need not be a Pareto improvement.
    rows = [{0: 2, 1: 1, 2: 1}]*3 + [{0: 1, 1: 2, 2: 1}]
    assert not any(y.count(2) == 2 and gains((2, 1, 1, 0), y) == 0
                   for y in house_states(rows))
    assert count == 699
    print("Scarce profiles", count, "plus two six-voter cases and displacement")


def arithmetic():
    count = 0
    for q in range(2, 42):
        for p in range(1, q):
            if gcd(p, q) != 1:
                continue
            c = Fraction(p, q)
            for n in range(1, 30):
                k = (p*n + q-1)//q
                for b in {k-1, k, n//2, 2*n//3}:
                    assert (b < k) == (q*b < p*n)
            for base, hi in [(22, 11), (36, 24)]:
                if c <= Fraction(hi, base):
                    extra = 2*q*hi - 2*p*base
                    assert extra >= 0 and extra % 2 == 0
                    assert c*(2*p*base+extra) == 2*p*hi
            # Artificial values stress both signs of the initial slack.
            j = q+1
            for n0, b, target in [(200, 45, 17), (200, 138, 30)]:
                x = max(0, ceil((c*n0-b-target)/(j-1-c*j)))
                y = max(0, ceil((target+b+(j-1)*x-c*(n0+j*x))/c))
                y += (-n0-j*x-y) % q
                slack = c*(n0+j*x+y)-b-(j-1)*x
                assert slack.denominator == 1 and target <= slack < target+q
            if 3*p < 2*q:
                Q, P = (q, p) if 2*p >= q else (2, 1)
                mod = q-p if 2*p >= q else p
                # The input has six vertices, clique target four.
                k = 4
                while True:
                    s = comb(k, 2)
                    v = k+2+(-(s+1)) % mod
                    r = s+v-k-1
                    n = Q*r//(Q-P)
                    if n-comb(v, 2) >= v and n-r <= r+s:
                        break
                    k += 1
                assert r % mod == 0 and r+s < n and n-s >= r
                quota = n-r
                extra = quota*q//p-n
                assert extra >= 0 and (n+extra)*c == quota
            count += 1
    assert count == 529
    print("Reduced proper fractions with denominator through 41", count)


if __name__ == "__main__":
    start = monotonic()
    for test in (basic, arithmetic, small, tests_marriage, packing, strict_houses,
                 scarcity_tests, local_group, triangle_tests):
        test()
    print(f"All checks passed in {monotonic()-start:.2f} s.")
