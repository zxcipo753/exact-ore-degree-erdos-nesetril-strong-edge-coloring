"""Exact Ore-degree strong edge coloring certificates, constant chains, and finite tests.

Standard library only; uses purely exact integer and rational arithmetic.
Loads the five-block integer certificate from certificate_ore.txt and verifies
its SHA-256 digest before checking all 118,950 coordinates, analytic constant
chains, small-graph enumerations, perturbations, and 54 negative controls.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path


def need(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def memo(func):
    cache = {}
    def lookup(*args):
        if args not in cache:
            cache[args] = func(*args)
        return cache[args]
    return lookup


PAIRS = [tuple((i, j) for j in range(n) for i in range(j)) for n in range(7)]
ALL = [(1 << len(p)) - 1 for p in PAIRS]



def bit(i, j):
    if i > j:
        i, j = j, i
    return 1 << (j * (j - 1) // 2 + i)


def jumps(a, b):
    return sum({bit(i, j) for i in a for j in b if i != j})


JOIN = tuple(tuple(jumps(a, b) for b in PAIRS[6]) for a in PAIRS[6])


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            break
        x = (x - 1) & mask


@memo
def states(mask):
    """All graph and red masks on a set of free pairs."""
    return tuple((g, r) for g in subsets(mask) for r in subsets(g))


def connected(n, g):
    vertices = {0}
    while True:
        before = len(vertices)
        for i, j in PAIRS[n]:
            if g & bit(i, j) and (i in vertices or j in vertices):
                vertices.update((i, j))
        if len(vertices) == before:
            return before == n


def linked(g, r):
    indices = [i for i in range(r.bit_length()) if (r >> i) & 1]
    return all(g & JOIN[i][j] for i, j in combinations(indices, 2))


def check_pattern(n, g, r):
    need(2 <= n <= 6 and 0 < g <= ALL[n] and connected(n, g), "graph")
    need(0 < r <= g and (r & g) == r, "red mask")
    need(linked(g, r), "unlinked red edges")


def transport(p):
    # Two short tables for moving the low eight and the remaining edge bits.
    images = [bit(p[i], p[j]) for i, j in PAIRS[len(p)]]
    def table(bits):
        t = [0]
        for b in bits:
            t.extend([a | b for a in t])
        return t
    return table(images[:8]), table(images[8:])


def move(g, p):
    return p[0][g & 255] | p[1][g >> 8]


def catalog():
    """Start with *all* graph masks. Use colour orbits only after labelling the graph."""
    table = [None] * 7
    labels = []
    for n in range(2, 7):
        lookup = table[n] = [None] * (1 << len(PAIRS[n]))
        maps = [(transport(p), transport(tuple(p.index(i) for i in range(n))))
                for p in permutations(range(n))]
        graph_count = 0
        for g in range(1, ALL[n] + 1):
            if lookup[g] or not connected(n, g):
                continue
            graph_count += 1
            aut, colours = [], {}
            for p, inv in maps:
                h = move(g, p)
                if g == h:
                    aut.append(p)
                lookup[h] = colours, inv[0], inv[1]
            for r in subsets(g):
                if r and r not in colours and linked(g, r):
                    key = len(labels)
                    labels.append((n, g, r))
                    for p in aut:
                        colours[move(r, p)] = key
        need(graph_count == (1, 2, 6, 21, 112)[n-2], "graph enumeration")
    need(Counter(n for n, _, _ in labels) == {2: 1, 3: 5, 4: 47, 5: 676, 6: 23061},
         "colour enumeration")
    triangles = [[bit(a, b) | bit(a, c) | bit(b, c)
                  for a, b, c in combinations(range(n), 3)] for n in range(7)]
    classes = Counter(max((bin(t & r).count("1") for t in triangles[n] if g & t == t),
                          default=0) for n, g, r in labels)
    need(classes == {0: 817, 1: 2632, 2: 9808, 3: 10533}, "triangle classes")
    return table, labels


def label(table, n, g, r):
    colours, lo, hi = table[n][g]
    return colours.get(lo[r & 255] | hi[r >> 8])


def pentagon(table):
    result = set()
    for n in range(2, 7):
        before = len(result)
        for rest in product(range(5), repeat=n-1):
            x = (0,) + rest
            g = sum(bit(i, j) for i, j in PAIRS[n] if (x[i]-x[j]) % 5 in (1, 4))
            if table[n][g]:
                r = label(table, n, g, g)
                need(r is not None, "pentagon compatibility")
                result.add(r)
        need(len(result)-before == (1, 1, 3, 5, 10)[n-2], "pentagon orders")
    need(len(result) == 20 and 0 in result, "pentagon support")
    return result


# Polynomials in the four quantities m, s, t, c. Keys are sorted monomials.
def plus(*terms):
    out = Counter()
    for term in terms:
        out.update(term)
    return {m: a for m, a in out.items() if a}


def times(*terms):
    out = {"": 1}
    for term in terms:
        acc = Counter()
        for m, a in out.items():
            for n, b in term.items():
                acc["".join(sorted(m+n))] += a*b
        out = acc
    return out


def scale(c, x):
    return {m: a*c for m, a in x.items()}


def minus(x, y):
    return plus(x, scale(-1, y))


UNIT = 4000000


def polys(par):
    s, t, m, c = (dict([(ch, 1)]) for ch in 'stmc')
    beta = {'': F(1, 2)}
    g = plus(t, m)
    base = minus(plus(beta, g), s)
    if not par:
        return base, (), ()
    l, h, slope, end, wt, cm = (F(p, 1000) for p in par)
    a = plus({'': end}, scale(slope, minus(s, {'': h})))
    left, right = minus(s, {'': l}), minus({'': h}, s)
    alt = minus({'': 2}, c)
    w = minus(alt, g)
    stronger = plus(base, w)
    x = plus(beta, scale(wt, alt), scale(1-wt, m), scale(cm, t))
    target = plus(minus(x, s), scale(-2, times(minus(x, a), minus(x, a))),
                  scale(F(1, h), times(minus(a, s), minus(a, s))))
    bb = (times(left, right), times(right, alt),
          times(right, stronger), times(left, stronger))
    tt = (times(left, w), times(right, w), times(right, g),
          times(right, base), times(left, base))
    return target, bb, tt


def integer(v):
    v = F(v)
    need(v.denominator == 1, 'nonintegral scale')
    return v.numerator


def moments(table):
    # Enumerate only linked placements, allowing collisions in images.
    samples = {}
    for word in ('', 't', 'c', 'm', 's', 'cc', 'cm', 'cs', 'ct',
                 'mm', 'ms', 'mt', 'ss', 'st', 'tt'):
        n = 2
        graph = red = 1
        hits = []
        for ch in word:
            if ch == 't':
                graph |= bit(0, n) | bit(1, n)
                n += 1
            else:
                graph |= bit(n, n+1)
                if ch == 's':
                    red |= bit(n, n+1)
                a, b = (bit(0, x) | bit(1, x) for x in (n, n+1))
                hits.extend((a, b) if ch == 'm' else (a | b,))
                n += 2
        cnt = [0] * 23790
        for other in subsets(ALL[n] ^ graph):
            g = other | graph
            if any(not g & w for w in hits) or not linked(g, red):
                continue
            colours, lo, hi = table[n][g]
            for r in subsets(g ^ red):
                mask = red | r
                j = colours.get(lo[mask & 255] | hi[mask >> 8])
                if j is not None:
                    cnt[j] += 1
        samples[word] = (cnt, 1 << (len(word)-word.count('t')))
    return samples


def polynomial_vector(poly, multiplier, samples):
    out = [0]*23790
    for word, a in poly.items():
        cnt, denom = samples[word]
        value = integer(F(multiplier*a, denom))
        for j, x in enumerate(cnt):
            if x:
                out[j] += value*x
    return out


@memo
def shift(k, s, t, g, r):
    if s == 0 or t == 0:
        return g, r
    p = transport(tuple(range(k)) + tuple(range(k+s, k+s+t)))
    return move(g, p), move(r, p)


@memo
def cross(k, s, t):
    return states(sum(bit(i, j) for i in range(k, k+s)
                     for j in range(k+s, k+s+t)))


def allowed_edge(n, g, u, v):
    need(0 <= u < v < n and g & bit(u, v), 'Ore edge')


def square(sums, op, v, data):
    k = int(data[0])
    length = {'S': 1, 'G': 3, 'R': 2}[op]
    arg = tuple(map(int, data[1:length]))
    need(k >= 1 and len(data) > length, 'square dimensions')
    cap = {'S': 6, 'G': 5, 'R': 4}[op]
    if op == 'R':
        need(arg[0] in (0, 1), 'interval side')
    flags = []
    root = None
    for string in data[length:]:
        t, g, r, z = map(int, string.split('.'))
        need(t >= 0 and k+2*t <= cap, 'flag size')
        check_pattern(k+t, g, r)
        typ = (g & ALL[k], r & ALL[k])
        if root is None:
            root = typ
            if op == 'G':
                allowed_edge(k, root[0], *arg)
        need(root == typ, 'root colours')
        need(z, 'zero coordinate')
        for s, a, b, w in flags:
            h, q = shift(k, s, t, g, r)
            sums[op, arg, k, s, t, a | h, b | q] += 2*v*z*w
        h, q = shift(k, t, t, g, r)
        sums[op, arg, k, t, t, g | h, r | q] += v*z*z
        flags.append((t, g, r, z))


def orbit_vertices(labels):
    # Transport a distinguished position to a representative, up to automorphism.
    trans = {}
    for n, g, r in labels:
        if n > 5:
            break
        for p, inv in short_perms(n):
            trans[n, move(g, p), move(r, p)] = (n, g, r, inv)
    return trans


@memo
def short_perms(n):
    return [(transport(p), tuple(p.index(i) for i in range(n)))
            for p in permutations(range(n))]


@memo
def extensions(n):
    return tuple((g, r, tuple(i for i in range(n) if g & bit(i, n)))
                 for g, r in states(ALL[n+1] ^ ALL[n]) if g)


def expand(table, trans, samples, raw, par, scale0):
    target, bb, tt = polys(par)
    result = polynomial_vector(target, scale0, samples)
    sums, deg, sigma = defaultdict(int), defaultdict(int), defaultdict(int)
    tally = Counter()
    def lin(n, g, r, v, w):
        a, b, c, inv = trans[n, g, r]
        deg[a, b, c, inv[v]] += w

    def ore(n, g, r, u, v, w):
        result[label(table, n, g, r)] -= 2*w
        lin(n, g, r, u, w)
        lin(n, g, r, v, w)

    def interval(n, g, r, j, w):
        need(j in (0, 1), 'interval side')
        y = w if j == 0 else -w
        result[label(table, n, g, r)] += integer(F(par[j]*y, 1000))
        sigma[n, g, r] -= y

    for line in raw:
        row = line.split()
        op, v = row[0], int(row[1])
        tally[op] += 1
        need(v > 0, 'multiplier')
        need(par or op in ('S', 'O', 'G', 'D', 'F'), 'interval required')
        if op in ('S', 'G', 'R'):
            square(sums, op, v, row[2:])
            continue
        z = tuple(map(int, row[2:]))
        if op in ('B', 'T'):
            family = bb if op == 'B' else tt
            need(len(z) == 1 and 0 <= z[0] < len(family), 'scalar index')
            p = polynomial_vector(family[z[0]], UNIT*v, samples)
            for q, weight in enumerate(p):
                result[q] -= weight
            continue
        if op == 'I':
            j, *z = z
        n, g, r, *rest = z
        check_pattern(n, g, r)
        need(n <= {'O': 5, 'D': 4, 'L': 4, 'U': 4, 'I': 3, 'F': 4}[op], 'growth order')
        if op in ('O', 'D', 'I'):
            u, w = rest[:2]
            allowed_edge(n, g, u, w)
            need(len(rest) == (4 if op == 'D' else 2), 'Ore fields')
        if op == 'O':
            ore(n, g, r, u, w, v)
        elif op in ('U', 'L'):
            need(not rest, 'interval fields')
            interval(n, g, r, int(op == 'U'), v*UNIT)
        elif op == 'I':
            interval(n, g, r, j, 2*v*UNIT)
            for h, q, nbr in extensions(n):
                m = int(u in nbr) + int(w in nbr)
                if m and label(table, n+1, g | h, r | q) is not None:
                    interval(n+1, g | h, r | q, j, -m*v*UNIT)
        elif op == 'D':
            x, y = rest[2:]
            allowed_edge(n, g, x, y)
            ore(n, g, r, u, w, 2*v*UNIT)
            for h, q, nbr in extensions(n):
                m = int(x in nbr) + int(y in nbr)
                if m and label(table, n+1, g | h, r | q) is not None:
                    ore(n+1, g | h, r | q, u, w, -m*v*UNIT)
        else:
            need(op == 'F' and len(rest) == 1 and 0 <= rest[0] < len(PAIRS[n])
                 and r & (1 << rest[0]), 'red anchor')
            u, w = PAIRS[n][rest[0]]
            result[label(table, n, g, r)] -= 4*v*UNIT
            for h, q, nbr in extensions(n):
                if u not in nbr and w not in nbr:
                    continue
                i = label(table, n+1, g | h, r | q)
                if i is not None:
                    if u in nbr and w in nbr:
                        result[i] += 2*v*UNIT
                    lin(n+1, g | h, r | q, n, 2*v*UNIT)
    for (op, arg, k, s, t, g, r), w in sums.items():
        if not w:
            continue
        n = k+s+t
        for a, b in cross(k, s, t):
            h, q = g | a, r | b
            i = label(table, n, h, q)
            if i is None:
                continue
            if op == 'S':
                result[i] -= w
            elif op == 'G':
                ore(n, h, q, arg[0], arg[1], w)
            else:
                interval(n, h, q, arg[0], w*2000)
    for (n, g, r), w in sigma.items():
        if not w:
            continue
        value = integer(F(w, 2))
        new = bit(n, n+1)
        for a, b in states(ALL[n+2] ^ ALL[n] ^ new):
            if a:
                i = label(table, n+2, g | a | new, r | b | new)
                if i is not None:
                    result[i] += value
    for n, g, r in sorted({(n, g, r) for n, g, r, _ in deg}):
        vec = [deg[n, g, r, j] for j in range(n)]
        for a, b, nbr in extensions(n):
            i = label(table, n+1, g | a, r | b)
            if i is not None:
                result[i] += sum(vec[j] for j in nbr)
    return result, tally


def check_counts(name, result, face, mult, tight, margin):
    need(min(result) >= 0, 'negative coefficient')
    zeros = {j for j, z in enumerate(result) if not z}
    need(zeros == (face if tight else set()), 'equality support')
    best = min(z for z in result if z)
    need(best*margin >= mult, 'residual margin')
    print(name, 'positive', len(result)-len(zeros), 'zero', len(zeros),
          'minimum in billionths', best*10**9//mult)


def check_block(table, labels, trans, face, samples, data):
    lines = data.strip().splitlines()
    top = lines[0].split()
    kind, mult, par = top[0], int(top[1]), tuple(map(int, top[2:]))
    need(mult > 0 and (kind, len(par)) in (('H', 0), ('P', 6)), 'header')
    result, tally = expand(table, trans, samples, lines[1:], par, mult)
    print('records', sorted(tally.items()))
    check_counts(kind+str(par), result, face, mult, not par or par[1] == 1250, 10**8)
    floors = {0: 3986429, 800: 6012794, 975: 868325, 1120: 223313, 1250: 283259}
    need(min(v for v in result if v)*10**9//mult == floors[par[1] if par else 0],
         'minimum in table')
    return par


N0 = 10**1000
ALPHA = F(1, 10**160)
Z = F(1, 10**24)
BETA = F(1, 10**18)
TAU = F(1, 10**6)
DEPTH = 10**340
THETA = F(1, 10**166)
HALF = F(1, 2)
BASE = F(5, 4)
LOSS = F(17, 25)
FORCE = F(11, 20)
PARAMETERS = ((500, 800, 380, 980, 180, 350),
              (800, 975, 510, 1100, 460, 300),
              (975, 1120, 550, 1180, 500, 290),
              (1120, 1250, 550, 1250, 500, 200))


def K(d):
    a, r = divmod(d, 4)
    return 5*a*a+2*a*r+r*r//4


def palette(n):
    return K(integer(2*n))


def check_ranges(rows):
    prev = 500
    for l, u, slope, end, w, mu in rows:
        need(l == prev and l < u <= 1250, 'interval coverage')
        need(0 <= w <= 500 and 0 <= mu <= 1000-w, 'denominator mixture')
        need(0 < end <= 1250 and 0 < 1000*end+slope*(l-u) <= 1250000, 'centre range')
        prev = u
    need(prev == 1250, 'final interval')


def certificates():
    check_ranges(PARAMETERS)
    table, labels = catalog()
    trans = orbit_vertices(labels)
    face = pentagon(table)
    defects = {label(table, 3, g, r) for g, r in [(3, 1), (7, 1), (7, 3), (7, 7)]}
    need(len(defects) == 4 and None not in defects and not face & defects, 'defect support')
    samples = moments(table)
    blocks = load_certificate()
    params = tuple(check_block(table, labels, trans, face, samples, data) for data in blocks)
    need(params == ((),)+PARAMETERS, 'certificate parameters')
    explicit_maps(table, labels, samples)
    negative_tables(table, trans, samples, blocks[0])


def extract_bounds(alpha=ALPHA, z=Z, beta=BETA):
    need(HALF >= F(8, 25)*BASE**2 and HALF*HALF*25 >= (2*BASE)**2,
         'reciprocal conversion')
    need(10**9*F(8, 25*10**8) > 1 and 10**9*alpha < z**4, 'defect conversion')
    need(16*2*BASE <= 40 and BASE*(alpha+40*10**9*alpha) < z**3, 'blue count')
    need(2*BASE*(25*alpha*F(1, z**4)+10**9*alpha*F(1, z**2)) < z**2,
         'degree deviations')
    need(2*BASE-2*z**3-z**2 >= (2*BASE-10*z**2)*(1+z**2), 'kept order lower')
    need(2*BASE <= (2*BASE+10*z**2)*(1-2*z**2), 'kept order upper')
    need(BASE*10**9*alpha < z**3 and 10*z**2+4*z <= 10*z, 'bad edges')
    need(2*z**2+5*z <= 10*z and 10*z+z**2 <= 11*z, 'red cleanup')
    lower, upper = 2*BASE-10*z, 2*BASE+10*z
    need(3-33*z > upper and 1-32*z > 0 and
         2*(11*z+F(1, 1-32*z)) < lower, 'bipartite bound')
    need(2*upper < 6*(1-10*z) and 2*upper-5*(1-10*z) <= 70*z, 'odd cycle')
    need(5*80*z*HALF == 200*z and HALF-200*z > 22*z, 'cycle replacement')
    need(255*z < beta, 'complete core sizes')
    need((BASE*N0-2) > (1-alpha)*(BASE*N0+2), 'near maximum weight')
    need(HALF*lower*(1-10*z)-125*z*(1+z**2)-4*beta*upper >= BASE-20*beta,
         'old red links')


def island_bounds(beta=BETA, tau=TAU, force=FORCE, loss=LOSS):
    need(3*(HALF-beta-tau) > 1+2*beta and HALF-beta-tau > F(49, 100),
         'full parts and degree')
    need(5*(HALF+beta)*4 < 12*(1-2*beta-2*tau), 'new vertices')
    need(5*(HALF+13*beta) < 3 and HALF-13*beta > F(49, 100) and
         beta*N0 >= 1, 'enlarged bags')
    need(2*tau+12*beta <= 3*tau and 36*tau <= 1, 'missing incidences')
    need(28*beta+3*tau <= 4*tau and 3*28+2 <= 100 and
         12*(1+2*beta) < 13, 'extra incidences')
    need(HALF-25*beta-3*tau-4*tau > F(48, 100) > F(1, 8)+4*beta,
         'flank candidates')
    need(N0 >= 72 and F(12, 8) <= 2 and 54*tau*100 < 1, 'pair savings')
    need(28*beta <= F(tau, 8) and 4*(1+4*tau) <= 5, 'mark and reach')
    need(force > 0 and 4*force*F(49, 100) > 1, 'forced crossing quadratic')
    need(tau-F(tau, 4) >= F(tau, 2) and HALF-beta-tau*HALF >= tau*HALF,
         'opposite subsets')
    need((tau*HALF)**2*HALF == F(tau**2, 8) and 20*HALF >= 10, 'row protection')
    need(1+20*tau+122*beta < BASE-beta, 'greedy extras')
    need(BASE-103*beta-10*tau > F(6, 5) > 13*beta, 'old Hall row')
    need(5*(HALF+13*beta)**2 <= BASE+70*beta, 'ordinary ceiling')
    need(70+1+2+110 <= 200 and 70+20+4 <= 200, 'omission count')
    need(200*beta < min(F(tau**2, 8), F(1, 10**6)), 'protected old link survives')
    need(3*(HALF-beta-F(1, 1000)) > F(149, 100), 'three reached bags')
    need(loss*149 >= 100*(1+4*tau) and 67*149 <= 10000 and
         F(67, 100) >= force and 2*loss >= 1, 'joint reach charge')


def parity_bounds(beta=BETA, force=FORCE, loss=LOSS, tau=TAU):
    m = F(49, 100)
    need(F(4, m)+F(9*tau, m*m) < 9, 'signed indices')
    need(loss*(HALF+13*beta)*HALF <= F(171, 1000) and
         loss*(HALF+13*beta)*5+4 <= 6, 'blocked colors upper')
    need(9*260*beta*HALF+F(9, N0) <= F(1, 100), 'product correction')
    need(F(3, 2*N0)+66*beta < F(1, 1000) and
         9*(1+66*beta)-F(99, 100) < 9, 'signed margin')
    need(999-4*171 == 315 and 100-15 == 85, 'coarse charging')
    need(min(2*315, 850)-3*171 > 1 and F(85, 900) > F(1, 1000),
         'strict large cases')
    need(m-F(2, 100) >= F(47, 100) and 2*(HALF+13*beta)+F(2, 100) < F(149, 100),
         'intact coverage')
    need(2*7+2 <= 16 <= 100 and 3*(HALF+13*beta) <= F(1503, 1000),
         'exceptional incidences')
    need(loss*1503+F(2500, N0)-1000 < 30 and 16*loss+4 < 101, 'omitted rows')
    need(force*(1+4*tau)*1503+F(2500, N0) < 999 and
         force*(1+4*tau)*16+4 < 101, 'no exterior blocker')
    need(47-2 > 4 and force*1503 <= 830 and 2*force*(1+4*tau)*16 <= 18,
         'exterior integrality')
    need(F(17, 100)*(F(745, 1000)-F(2, 100))-F(1, N0) > F(1, 1000) and
         16+18 <= 101, 'linear clique stability')
    for r in range(4):
        # Coefficients of 16*(5*n^2/4-K) as a function of a.
        need(0 <= 8*r <= 32 and 0 <= 5*r*r-16*(r*r//4) <= 8*r,
             'residue correction')
        need(8*r*N0+5*r*r-16*(r*r//4) <= 32*N0+8*r, 'palette rounding')


def walk_bounds(n=N0, alpha=ALPHA, t=DEPTH, theta=THETA, act=None):
    d = 2*n*n
    k = alpha*d//200
    p = F(1, 10**5*t) if act is None else act
    rho = 1-alpha*HALF
    need(alpha*d >= 400 and k >= F(alpha*d, 400), "reserve rounding")
    # Replace k by its real upper bound so the comparison persists for larger n.
    need(2*n+4*F(alpha*d, 200)+t <= F(alpha*d, 16), "main list loss")
    need(3*k < n*n and 2*palette(n) >= 5*n*n*HALF-2*n, "main palette sizes")
    need(1-alpha <= rho*(1-alpha*F(1, 4)) and 1-alpha*F(1, 4) >= F(4, 5),
         "clique contraction")
    need(t >= 1 and (2*t+1) < 10*t and 50*t*t <= d*theta, "opening marginals")
    need(rho*(1+alpha*HALF) <= 1 and (1+t*alpha*HALF)*theta > 1,
         "arrival tail")
    need(theta*128*400 <= alpha, "endpoint load")
    need(0 < p < 1 and p*(t+1)+5*p*t <= 7*p*t < F(1, 512),
         "proposal conflicts")
    lam = F(1, 512)
    need(8*lam < 1 and 16*lam*16 <= 1-8*lam, "forest exponential moment")
    need(F(1, 4)*HALF-F(1, 16) >= F(1, 16), "forest tail")
    need(HALF*F(1, 16)-F(1, 128) >= F(1, 64), "endpoint tail")
    need(HALF*F(1, 8) >= F(1, 64) and HALF*F(1, 16) >= F(1, 64),
         "start tails")
    need(2*(2*t+2) == 4*t+4 and 8*t+20 < F(p*alpha*n, 25600),
         "local dependency margin")
    need(HALF*F(1, 4)-F(1, 16) >= F(1, 16) and HALF+p*F(1, 16) < 1,
         "round contraction")


def sizes(n):
    a = n//2
    return a, a, n-a, n-a, a


def edge(x, y):
    return (x, y) if x < y else (y, x)


def parts(ns, start=0):
    result = []
    for size in ns:
        result.append(tuple(range(start, start+size)))
        start += size
    return tuple(result)


def vertices(c):
    return {x for group in c for x in group}


def links(c):
    return {edge(x, y) for i in range(5) for x in c[i] for y in c[i-1]}


def neighborhoods(g):
    adj = {}
    for x, y in g:
        need(x < y, "loop or noncanonical edge")
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    return adj


def conflict(adj, e, f):
    x, y = e
    u, v = f
    # The two endpoints of e belong to the union of their open neighborhoods.
    return u in adj[x] or v in adj[x] or u in adj[y] or v in adj[y]


def audit_coloring(n, g, colors, complete=True):
    adj = neighborhoods(g)
    need(all(len(adj[x])+len(adj[y]) <= 2*n for x, y in g), "Ore bound")
    need(set(colors) <= g, "painted nonedge")
    if complete:
        need(len(colors) == len(g), "unpainted edge")
    groups = {}
    for e, color in colors.items():
        need(0 <= color < palette(n), "palette violation")
        groups.setdefault(color, []).append(e)
    # Independent of the neighborhood predicate used during construction.
    for group in groups.values():
        for e, f in combinations(group, 2):
            need(not set(e).intersection(f), "equal colors meet")
            need(all(edge(x, y) not in g for x in e for y in f), "equal colors see a link")
    return len(groups)


def check_clique(g, subset):
    adj = neighborhoods(g)
    need(set(subset) <= g, "clique uses nonedge")
    need(all(conflict(adj, e, f) for e, f in combinations(subset, 2)), "nonclique")


def check_pairs(g, ordinary, pairs):
    used = set()
    for e, f in pairs:
        need(e in ordinary and f in ordinary, "pair outside ordinary edges")
        need(e not in used and f not in used, "reused flanking edge")
        need(set(e).isdisjoint(f), "pair shares endpoint")
        need(not any(edge(x, y) in g for x in e for y in f), "pair has cross edge")
        used.update((e, f))
    return used


def check_hole_matching(holes, chosen):
    endpoints = set()
    for e in chosen:
        need(e in holes, "matched present edge")
        need(endpoints.isdisjoint(e), "matched holes intersect")
        endpoints.update(e)
    need(all(not endpoints.isdisjoint(e) for e in holes), "hole matching not maximal")
    return endpoints


def flanking_pairs(g, c):
    ordinary = links(c) & g
    holes = links(c)-ordinary
    chosen = []
    endpoints = set()
    for e in sorted(holes):
        if endpoints.isdisjoint(e):
            chosen.append(e)
            endpoints.update(e)
    need(endpoints == check_hole_matching(holes, chosen), "matched endpoint set")
    pairs = []
    for x, y in chosen:
        if not any(x in c[i] and y in c[(i+1) % 5] for i in range(5)):
            x, y = y, x
        i = next(j for j in range(5) if x in c[j])
        need(y in c[(i+1) % 5], "orientation of missing link")
        right = [b for b in c[(i+2) % 5] if b not in endpoints
                 and edge(y, b) in g and edge(x, b) not in g]
        for a in c[i-1]:
            if a in endpoints or edge(x, a) not in g or edge(y, a) in g:
                continue
            # Use every available mate in the small examples.
            for b in right:
                if edge(a, b) not in g:
                    pairs.append((edge(x, a), edge(y, b)))
                    right.remove(b)
                    break
    check_pairs(g, ordinary, pairs)
    return pairs, len(chosen)


def representatives(rows):
    """Find distinct representatives by alternating paths."""
    owner = {}

    def search(e, seen):
        for j in sorted(rows[e]):
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or search(owner[j], seen):
                owner[j] = e
                return True
        return False

    for e in sorted(rows, key=lambda f: (len(rows[f]), f)):
        need(search(e, set()), "Hall obstruction")
    result = {e: j for j, e in owner.items()}
    need(set(result) == set(rows) and all(j in rows[e] for e, j in result.items()),
         "matching output")
    return result


def exterior_of(g, c):
    inside = vertices(c)
    return {e for e in g if inside.isdisjoint(e)}


def completed(n, g, c, frozen, pairs):
    """Freeze the exterior, then color extras, pairs, and ordinary singletons."""
    need(set(frozen) == exterior_of(g, c), "wrong frozen domain")
    audit_coloring(n, g, frozen, False)
    adj = neighborhoods(g)
    ordinary = links(c) & g
    used = check_pairs(g, ordinary, pairs)
    colors = dict(frozen)
    paint = set(range(palette(n)))
    bans = {e: {j for f, j in frozen.items() if conflict(adj, e, f)}
            for e in g-set(frozen)}
    extra = g-set(frozen)-ordinary
    assigned = set()
    for e in sorted(extra):
        allowed = paint-bans[e]-assigned
        need(allowed, "extra edge list empty")
        i = next(i for i in range(5) if any(v in c[i] for v in e))
        old = [edge(a, b) for a in c[i-2] for b in c[(i+2) % 5]
               if edge(a, b) in ordinary and not conflict(adj, e, edge(a, b))]
        good = [j for j in sorted(allowed) if 2*sum(j not in bans[f] for f in old) >= len(old)]
        need(good, "opposite link protection")
        j = good[0]
        colors[e] = j
        assigned.add(j)
    pair_colors = set()
    for e, f in pairs:
        options = paint-assigned-bans[e]-bans[f]
        need(options, "pair list empty")
        j = min(options)
        colors[e] = colors[f] = j
        pair_colors.add(j)
        assigned.add(j)
    rows = {}
    for e in ordinary-used:
        rows[e] = paint-pair_colors-bans[e]-{colors[f] for f in extra if conflict(adj, e, f)}
    colors.update(representatives(rows))
    need(all(colors[e] == j for e, j in frozen.items()), "frozen color moved")
    audit_coloring(n, g, colors)
    return colors


def star(g, v, leaves, first_color=0):
    result = {}
    for i, u in enumerate(leaves):
        e = edge(v, u)
        need(e not in g, "duplicate star edge")
        g.add(e)
        result[e] = first_color+i
    return result


def baseline_and_holes(n):
    c = parts(sizes(n))
    g = links(c)
    k = palette(n)
    need(len(g) == k == (5*n*n-(n % 2)*(2*n-1))//4 <= 5*n*n//4,
         "attaining edge count")
    need(audit_coloring(n, g, completed(n, g, c, {}, [])) == k, "attaining palette")
    phi, delta = reciprocal(n, g, g)
    need((phi == 1) == (n % 2 == 0) and delta == 0,
         "sharp clique parity")
    bip = {edge(x, y) for x in range(n) for y in range(n, 2*n)}
    need(reciprocal(n, bip, bip) == (F(2, 3), 0), "defect alone is insufficient")
    count = 0
    savings = 0
    for i in range(5):
        for x, y in product(c[i], c[(i+1) % 5]):
            h = g-{edge(x, y)}
            left = {edge(x, a) for a in c[i-1]}
            right = {edge(y, b) for b in c[(i+2) % 5]}
            adj = neighborhoods(h)
            nonconflicts = sum(not conflict(adj, e, f) for e, f in combinations(h, 2))
            need(nonconflicts == len(left)*len(right), "single deletion pair count")
            pairs, r = flanking_pairs(h, c)
            shorter = min((left, right), key=len)
            need(r == 1 and len(pairs) == len(shorter), "single deletion saving")
            colors = completed(n, h, c, {}, pairs)
            lower = h-shorter
            check_clique(h, lower)
            need(len(set(colors.values())) == len(lower), "single deletion optimality")
            count += 1
            savings += len(pairs)
    need(count == k, "single deletion coverage")
    return count, savings


def perturbations(n):
    c = parts(sizes(n))
    base = links(c)
    k = palette(n)
    a = n//2
    examples = []
    x, y = c[0][0], c[1][0]

    def test(name, g, frozen, matching, minimum, excess=True):
        pairs, r = flanking_pairs(g, c)
        need(r == matching and len(pairs) >= minimum, name+" packing")
        if excess:
            need(len(g) > k, name+" edge excess")
        out = completed(n, g, c, frozen, pairs)
        need(len(set(out.values())) <= k, name+" color count")
        examples.append((name, len(pairs)))
        return out

    # Two missing links share their middle endpoint. Refill that endpoint.
    for j, name in ((0, "within"), (2, "chord")):
        other = c[j][1]
        g = base-{edge(x, y), edge(other, y)}
        g.update((edge(x, other), edge(y, 100), edge(y, 101)))
        test(name, g, {}, 1, a-1)
    # A center touching both ends of a missing link, with an exterior star.
    g = base-{edge(x, y)}
    g.update((edge(x, 100), edge(y, 100)))
    frozen = star(g, 100, range(101, 101+n-2))
    test("outside center", g, frozen, 1, a)
    # One true triangle in the perturbation.
    g = base-{edge(x, y), edge(c[0][1], c[1][1])}
    g.update((edge(x, 100), edge(c[1][1], 100), edge(y, 101)))
    test("triangle", g, {}, 2, 2*a)
    # Many holes at one vertex. The opposite flanks still supply a matching.
    g = base-{edge(x, v) for v in c[1]}
    g.update(edge(x, 100+i) for i in range(a))
    g.update(edge(v, 200+i) for i, v in enumerate(c[1]))
    test("colliding holes", g, {}, 1, a)
    # One outside vertex splits its degree between the core and private leaves.
    g = base-{edge(u, v) for u, v in zip(c[0], c[1])}
    g.update(edge(u, 100) for u in c[0])
    frozen = star(g, 100, range(101, 101+n-a))
    test("split vertex", g, frozen, a, a*a)
    # First finish the second island, then reinsert the first.
    c2 = parts(sizes(n), 50)
    u, v = c2[0][0], c2[1][0]
    second = links(c2)-{edge(u, v)}
    frozen = completed(n, second, c2, {}, flanking_pairs(second, c2)[0])
    g = (base-{edge(x, y)}) | second
    g.add(edge(x, u))
    test("bridge", g, frozen, 1, a)
    g.add(edge(y, v))
    test("two bridges", g, frozen, 1, a)
    if n % 2:
        # No slack on the ordinary clique even with a spare stub at every A0 vertex.
        g = base | {edge(x, c[0][1])}
        out = test("odd internal", g, {}, 0, 0)
        need(len(set(out.values())) == k, "odd internal exact reuse")
        g = set(base)
        frozen = {}
        for i, t in enumerate(c[0]):
            center = 100+i*20
            g.add(edge(t, center))
            frozen.update(star(g, center, range(center+1, center+n)))
        out = test("odd exterior", g, frozen, 0, 0)
        need(len(set(out.values())) == k, "odd exterior exact reuse")
        g2 = links(c2)
        frozen = completed(n, g2, c2, {}, [])
        out = test("odd tight bridge", base | g2 | {edge(x, u)}, frozen, 0, 0)
        need(len(set(out.values())) == k, "odd tight bridge exact reuse")
    return examples


def check_frozen_clique(n, g, q, frozen):
    audit_coloring(n, g, frozen, False)
    check_clique(g, q)
    need(set(frozen).isdisjoint(q), "target is frozen")
    adj = neighborhoods(g)
    blocked = set.intersection(*({j for f, j in frozen.items() if conflict(adj, e, f)}
                                 for e in q))
    need(palette(n)-len(blocked) >= len(q), "frozen clique loses too many colors")


def island_first(n):
    a = n//2
    k = palette(n)
    xy = edge(0, 1)
    g = {xy}
    frozen = {}
    bridge = (list(range(n-1)), list(range(n-1, 2*n-2)))
    rest = list(range(2*n-2, k))
    cut = k//2-(n-1)
    targets = (bridge[1]+rest[:cut], bridge[0]+rest[cut:])
    cases = []
    for s in (0, 1):
        seq = targets[s]
        need(n-1 <= len(seq) <= (n-1)**2, "attachment star coverage")
        for j in range(n-1):
            c = parts((a-1, a, a, a, a), 100*(1+j+s*(n-1)))
            e = links(c)
            u = c[1][0]
            b = edge(s, u)
            local = sorted(f for f in e if u in f)
            need(len(e) == k-n and len(local) == n-1, "shrunken copy")
            colors = {f: seq[(j*(n-1)+i) % len(seq)] for i, f in enumerate(local)}
            unused = set(range(k))-set(bridge[s])-set(colors.values())
            colors.update(zip(sorted(e-set(local)), sorted(unused)))
            colors[b] = bridge[s][j]
            frozen.update(colors)
            g.update(colors)
            cases.append((c, e | {b}))
    need(set(frozen) == g-{xy}, "first-order domain")
    audit_coloring(n, g, frozen, False)
    # Verify a complete coloring by the reverse order on exactly the same graph.
    stage = {xy}
    valid = {xy: 0}
    for c, add in cases:
        stage = stage | add
        valid = completed(n, stage, c, valid, [])
    need(stage == g, "reverse construction domain")
    audit_coloring(n, g, valid)
    return n, g, {xy}, frozen


def boundary_first(n):
    a = n//2
    c = parts((a, a+1, a, a, a))
    q = links(c)
    g = set(q)
    exterior = {}
    boundary = {}
    index = 0
    for i in (1, 3, 4):
        for j, u in enumerate(c[i]):
            center = 100+20*index
            index += 1
            g.add(edge(u, center))
            boundary[edge(u, center)] = n-1+j+(a+1 if i == 3 else 0)
            exterior.update(star(g, center, range(center+1, center+n)))
    frozen = dict(exterior)
    frozen.update(boundary)
    need(set(frozen) == g-q and len(q) == palette(n)-n, "second-order domain")
    audit_coloring(n, g, frozen, False)
    valid = completed(n, g, c, exterior, [])
    audit_coloring(n, g, valid)
    # Direct K-1 construction in the order comparison. Each opposite link
    # has a private set of edges paired to the crossings of one part.
    direct = dict(exterior)
    color = n-1
    for i in (1, 3, 4):
        mates = [edge(x, y) for x in c[i-2] for y in c[(i+2) % 5]]
        crossing = [e for e in sorted(boundary) if e[0] in c[i]]
        need(len(mates) >= len(crossing) == len(c[i]), "direct opposite capacity")
        for e, f in zip(crossing, mates):
            direct[e] = direct[f] = color
            color += 1
    for f in sorted(q-set(direct)):
        direct[f] = color
        color += 1
    need(audit_coloring(n, g, direct) == palette(n)-1, "direct boundary repair")
    return n, g, q, frozen


def cyclesum(x):
    return sum(x[i]*x[i-1] for i in range(5))


def extremal(d):
    a, r = divmod(d, 4)
    return (a+r-r//2, a+r//2, a, a, a)


def arithmetic_sweeps():
    count = signed = profiles = covers = capacity = 0
    # Enumerate every 5-tuple in [0,20]^5 whose smallest feasible D is <=20.
    opt = [0]*21
    for a in range(21):
        for b in range(21-a):
            for c in range(21-a-b):
                for d in range(21-a-b-c):
                    for e in range(21-a-b-c-d+min(a,b,c,d)):
                        x = a,b,c,d,e
                        bound = sum(x)-min(x)
                        need(bound <= 20, 'tuple range')
                        opt[bound] = max(opt[bound], cyclesum(x))
                        count += 1
    for d in range(21):
        x = extremal(d)
        need(max(opt[:d+1]) == K(d) == cyclesum(x) and sum(x)-min(x) <= d,
             'integer extremum')
        need(0 <= 5*d*d-16*K(d) <= 8*d, 'rounding loss')
        if d % 2 == 0:
            need(K(d) == (d//2)**2 + (d//4)**2, 'even specialization')
    for d in range(20, 24):
        a, r = divmod(d, 4)
        for off in product(range(-2, 3), repeat=5):
            x = tuple(a+i for i in off)
            h, k = 5*a+r-sum(x), sum(x)-d
            y = tuple(u-k for u in x)
            pos = tuple(max(t, 0) for t in y)
            S, W = sum(y), sum(pos)-sum(y)
            need(S == r+4*h and k == a-h, 'signed coordinates')
            need(cyclesum(x) == 5*k*k+2*k*S+cyclesum(y) and
                 cyclesum(y) <= (S+W)**2//4+W**2//4, 'signed product')
            need(5*k*k+2*k*S+S*S//4 == K(d)-2*a*h+h*h, 'order identity')
            deg = [x[i-1]+x[(i+1) % 5] for i in range(5)]
            need(all(d-deg[i]-deg[i-1] == y[(i+2) % 5] for i in range(5)),
                 'link deficit')
            signed += 1
    for r, h in product(range(4), range(2)):
        a, S = 10, r+4*h
        d = 4*a+r
        for y in product(range(S+1), repeat=5):
            if sum(y) != S:
                continue
            x = tuple(a-h+j for j in y)
            loss = K(d)-cyclesum(x)
            need(loss >= 2*a*h-h*h, 'complete links slack')
            profiles += 1
            for u in product(range(S//2+1), repeat=5):
                if sum(u) > S//2 or any(u[i]+u[i-1] > y[(i+2) % 5] for i in range(5)):
                    continue
                capacity += 1
                if h == 0:
                    need(sum(u) <= 1, 'one spare bag')
                if not all(u[i]+u[i-1] for i in range(5)):
                    continue
                need(h == 1 and r >= 2 and sum(u) == 3 and max(u) == 1, 'cover type')
                need(all(not u[i] or not (u[i-1] and u[(i+1) % 5]) for i in range(5)),
                     'zero neighbour')
                outside = max(d-x[i-1]-x[(i+1) % 5]-1 for i in range(5) if u[i])
                need(outside <= loss+1, 'external degree correction')
                if u == (0, 1, 0, 1, 1):
                    key = None if r == 2 else next(i for i,j in enumerate(y) if j > (1,2,1,1,1)[i])
                    expected = {None:(1,1), 0:(1,2), 1:(2,2), 2:(1,2), 3:(2,2), 4:(2,2)}
                    need((loss-2*a, outside-2*a) == expected[key], 'profile table')
                covers += 1
    need((count, signed, profiles, capacity, covers) == (60361,12500,792,3102,30), 'capacity coverage')
    print('Tuple optimum D=0..20', count, 'signed tests', signed, 'near orders',
          profiles, 'capacities', capacity, 'tight covers', covers)


def reciprocal(n, g, subset):
    check_clique(g, subset)
    adj, red = neighborhoods(g), neighborhoods(subset)
    q = len(subset)
    br = sum(len(s)*(len(adj[v])-len(s)) for v,s in red.items())
    t6 = 2*sum(len(red[x] & red[y]) for x,y in subset)
    delta = F(br+t6, 2*q*n)
    phi = blue = slack = moment = 0
    for x,y in subset:
        a, b = len(adj[x]), len(adj[y])
        need(a+b <= 2*n, 'Ore anchor')
        s = adj[x] | adj[y]
        c = sum(conflict(adj, (x,y), e) for e in g)
        m = sum(u in s and v in s for u,v in g)
        t = len(adj[x] & adj[y])
        need(c+m == sum(len(adj[v]) for v in s), 'union degree identity')
        h = 2*n*n-c-m-t*n
        need(h >= (n-a)**2+(n-b)**2, 'compensated degree count')
        slack += h
        moment += m+t*n
        blue += c-q
        phi += F(2, 5*n*n-2*c)
    s = F(q, n*n)
    need(blue <= 4*n*br and phi <= F(2*q, 5*n*n-2*q)+F(16*br, n**3), 'blue charge')
    need(HALF+F(moment, n*n*q)-s >= F(delta, 10**8), 'sample first moment')
    need(phi <= 1-F(delta, 10**9) and s <= BASE-F(delta, 2*10**8), 'sample reciprocal')
    if s >= HALF:
        need(1-phi >= F(8*delta, 25*10**8)+F(slack, 25*n*n*q), 'sample stability')
    return phi, delta


def bits(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x -= y


def maximal(adj, q, todo, done):
    if not todo:
        if not done:
            yield q
        return
    pivot = ((todo | done) & -(todo | done)).bit_length()-1
    choose = todo & ~adj[pivot]
    for i in bits(choose):
        h = 1 << i
        yield from maximal(adj, q | h, todo & adj[i], done & adj[i])
        todo ^= h
        done |= h


def color_search(adj, left, groups, k):
    if not left:
        return True
    v = (left & -left).bit_length()-1
    y = 1 << v
    for i, g in enumerate(groups):
        if not g & adj[v]:
            groups[i] |= y
            if color_search(adj, left ^ y, groups, k):
                return True
            groups[i] = g
    if len(groups) < k:
        groups.append(y)
        if color_search(adj, left ^ y, groups, k):
            return True
        groups.pop()
    return False


def small_graphs():
    totals, asymmetric = Counter(), Counter()
    best, chrom = Counter(), Counter()
    clique_count = 0
    size = [bin(j).count('1') for j in range(1 << 15)]
    for order in range(2, 7):
        for g in range(1, ALL[order]+1):
            edges = list(bits(g))
            deg = [0]*order
            for i in edges:
                x, y = PAIRS[order][i]
                deg[x] += 1
                deg[y] += 1
            d = max(deg[x]+deg[y] for x,y in (PAIRS[order][i] for i in edges))
            totals[d] += 1
            if 2*max(deg) > d:
                asymmetric[d] += 1
            adj = [0]*len(PAIRS[order])
            for i in edges:
                adj[i] = sum(1 << j for j in edges if i != j and g & JOIN[i][j])
                a, b = (deg[x] for x in PAIRS[order][i])
                need(size[adj[i]] <= (a-1)*(d-a)+(b-1)*(d-b), 'open degree bound')
                need(4*(size[adj[i]]+1) <= 2*d*d-(2*a-d)**2-(2*b-d)**2, 'quadratic drop')
            cliques = list(maximal(adj, 0, g, 0))
            clique_count += len(cliques)
            q = max(cliques, key=size.__getitem__)
            k = size[q]
            best[d] = max(best[d], k)
            need(k <= K(d), 'small Ore clique maximum')
            while k <= K(d) and not color_search(adj, g ^ q, [1 << i for i in bits(q)], k):
                k += 1
            need(k <= K(d), 'small Ore coloring maximum')
            chrom[d] = max(chrom[d], k)
    need(sum(totals.values()) == 33861 and clique_count == 49829, 'small graph coverage')
    need(all(best[d] == chrom[d] == K(d) for d in range(2, 6)), 'attainable small graphs')
    print('Labelled graphs through six vertices', sum(totals.values()), 'maximal cliques', clique_count)
    print('D, number of hosts, asymmetric hosts, maximum clique, maximum chromatic index')
    for d in sorted(totals):
        print(d, totals[d], asymmetric[d], best[d], chrom[d])


def check_crossing(n, adj_counts, full):
    total = sum(adj_counts)
    need(total <= n*(1+4*TAU), 'exterior over capacity')
    need(all(adj_counts[i]*100 >= 49*n for i in full), 'spurious full part')
    need(all((i+2) % 5 not in full for i in full), 'unabsorbed full pair')
    forced = sum(adj_counts[i] for i in range(5) if
                 (i+2) % 5 in full or (i-2) % 5 in full)
    need(forced <= max(0, total-F(49*n, 100)), 'forced count')
    need(n*forced <= FORCE*total*total, 'forced quadratic')
    need(n*forced+F(total*((1+4*TAU)*n-total)*100,149) <= LOSS*total*n, 'coupled charge')


def additions():
    halls = hubs = tests = 0
    for d in range(2, 33):
        n = F(d, 2)
        for a in range(1, d):
            b = d-a
            g = {edge(x,y) for x in range(a) for y in range(a,d)}
            need(len(g) == a*b <= K(d), 'bipartite bound')
            check_clique(g, g)
            audit_coloring(n, g, {e:i for i,e in enumerate(sorted(g))})
            hubs += int(a != b)
        for a in range(1, d):
            for b in range(1, d-a+1):
                need(a*(d-a)+b*(d-b) == 2*n*n-(a-n)**2-(b-n)**2, 'degree identity')
                need(max(d-a,d-b) >= n, 'common neighbour budget')
        c = parts(extremal(d))
        g = links(c)
        need(len(g) == K(d), 'Ore sharp count')
        audit_coloring(n, g, {e:i for i,e in enumerate(sorted(g))})
        phi, _ = reciprocal(n, g, g)
        need((phi == 1) == (d % 4 == 0), 'real equality classification')
        if 8 <= d <= 15:
            for e in sorted(g):
                h = g-{e}
                pairs, j = flanking_pairs(h, c)
                need(j == 1 and len(pairs) >= d//4, 'Ore perturbed matching')
                completed(n,h,c,{},pairs)
                halls += 1
    for a in range(2, 7):
        # D=4a+1. Drop two incident edges, then give their common
        # endpoint a private neighbour of degree 2a+2.
        d = 4*a+1
        n = F(d, 2)
        c = parts((a,)*5)
        g = links(c)
        x = c[0][0]
        g.difference_update(edge(x,y) for y in c[1][:2])
        g.add(edge(x,100))
        frozen = star(g,100,range(101,101+2*a+1))
        adj = neighborhoods(g)
        need(len(adj[100]) > n and len(adj[x])+len(adj[100]) == d, 'asymmetric crossing')
        completed(n,g,c,frozen,flanking_pairs(g,c)[0])
        # One further high vertex can touch a leaf of a core neighbour.
        g.add(edge(101,200))
        frozen.update(star(g,200,range(201,201+d-3),2*a+2))
        frozen[edge(101,200)] = 2*a+1
        need(len(neighborhoods(g)[200]) == d-2, 'second layer hub')
        completed(n,g,c,frozen,flanking_pairs(g,c)[0])
        tests += 2
        # The central edge has a very dense neighbourhood but a low end.
        n = 2*a+1
        core = links(c)
        g = core | {edge(u,100) for u in c[3]} | {edge(u,101) for u in c[1]+c[4]}
        g.add((100,101))
        q = core | {(100,101)}
        adj = neighborhoods(g)
        need(len(g) == K(2*n)-a and len(adj[100]) == a+1 and
             all(conflict(adj,(100,101),e) for e in g), 'pointwise witness')
        audit_coloring(n,g,{},False)
        reciprocal(n,g,q)
        g.add((100,102))
        star(g,102,range(103,103+a-1))
        adj = neighborhoods(g)
        need(len(g) == K(2*n) and len(adj[100]) == a+2 and
             all(conflict(adj,(100,101),e) for e in g), 'exact closed size')
        audit_coloring(n,g,{},False)
        reciprocal(n,g,q)
        tests += 2
    need((hubs, halls, tests) == (480,326,20), 'construction coverage')
    print('Asymmetric complete bipartite hosts', hubs, 'Ore deletions', halls,
          'interface and density examples', tests)
def local_sweeps():
    count = 0
    for row in product((0, 1, 10, 25, 40, 49, 50), repeat=5):
        if sum(row) > 100:
            continue
        for flags in product(*[(0, 1) if v >= 49 else (0,) for v in row]):
            full = {i for i, x in enumerate(flags) if x}
            if all((i+2) % 5 not in full for i in full):
                check_crossing(100, row, full)
                count += 1
    covers = 0
    for bits in product((0, 1), repeat=5):
        if all(bits[i] or bits[i-1] for i in range(5)):
            need(sum(bits) >= 3, "cover lower bound")
            covers += 1
    need(covers == 11, "five-cycle covers")
    print("Exterior incidence profiles", count, "cycle covers", covers)


def explicit_maps(table, labels, samples):
    # Count actual maps with repetitions. Sum over the orbit, then
    # divide by its number of labellings, determined by permutations.
    cyc = links(parts((1,)*5))
    path = {(0,1), (1,2), (2,3), (3,4)}
    mixed = {(0,1), (0,2), (0,3), (1,2), (3,4)}
    for g, red in [(cyc,cyc), (path,{(0,1),(2,3)}),
                   (mixed, mixed-{(1,2)}), (mixed, {(0,1),(0,2),(1,2)})]:
        check_clique(g,red)
        adj = neighborhoods(g)
        d = max(len(adj[x])+len(adj[y]) for x,y in g)
        n = F(d,2)
        counts = Counter()
        for j in range(2,7):
            for p in product(range(5), repeat=j):
                f = r = 0
                for a,b in PAIRS[j]:
                    e = edge(p[a],p[b])
                    if e in g:
                        f |= bit(a,b)
                    if e in red:
                        r |= bit(a,b)
                if not r or not table[j][f]:
                    continue
                idx = label(table,j,f,r)
                need(idx is not None, 'lost induced map')
                counts[idx] += 1
        weights = {}
        for idx, number in counts.items():
            j,f,r = labels[idx]
            orbit = {(move(f,t),move(r,t)) for t,_ in short_perms(j)}
            need(number % len(orbit) == 0, 'orbit multiplicity')
            weights[idx] = F(number, len(orbit)*2*len(red)*n**(j-2))
        expected = Counter()
        for x,y in red:
            s = adj[x] | adj[y]
            v = {'s': F(len(red),n*n), 't': F(len(adj[x] & adj[y]), n),
                 'c': F(sum(u in s or w in s for u,w in g),n*n),
                 'm': F(sum(u in s and w in s for u,w in g),n*n)}
            for word in samples:
                z = F(1,len(red))
                for ch in word:
                    z *= v[ch]
                expected[word] += z
        for word,(vector,denom) in samples.items():
            need(sum(vector[idx]*w for idx,w in weights.items()) == expected[word]*denom,
                 'map moment '+word)
    print('Map witnesses', 4, 'monomials per host', len(samples))


def profile_tests():
    count = 0
    for a in (3,4):
        for r in (2,3):
            d = 4*a+r
            n = F(d,2)
            for pos in (range(5) if r == 3 else (None,)):
                y = tuple(t+int(i==pos) for i,t in enumerate((1,2,1,1,1)))
                c = parts(tuple(a-1+t for t in y))
                for split in (False, True):
                    g = links(c)
                    q = len(g)
                    outward = {}
                    serial = 0
                    for i in (1,3,4):
                        for j,u in enumerate(c[i]):
                            w = 100 if split and (i==1 or i==3 and j==0) else 200+50*serial
                            serial += 1
                            outward.setdefault(w, []).append(u)
                            g.add(edge(u,w))
                    ext = {}
                    adj = neighborhoods(g)
                    cap = 0
                    for w,near in outward.items():
                        bound = min(d-len(adj[u]) for u in near)
                        cap = max(cap,bound)
                        ext.update(star(g,w,range(w+1,w+1+bound-len(near))))
                    need(cap <= K(d)-q+1, 'profile cap')
                    if not split and pos in (0,2):
                        need(cap == K(d)-q+1, 'odd one-unit example')
                    completed(n,g,c,ext,[])
                    count += 1
        # Separated bigger bags are allowed by Ore even though
        # a vertex is above the individual degree cap.
        g = links(parts((a,a,a+1,a,a+1)))
        audit_coloring(2*a+1,g,{},False)
        need(max(map(len,neighborhoods(g).values())) == 2*a+2 and len(g) == K(4*a+2)-1,
             'separated Ore example')
    need(count == 24, 'profile coverage')
    print('Tight exterior profiles checked', count)


NEG = []


def reject(name, expected, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except RuntimeError as exc:
        if str(exc) != expected:
            raise RuntimeError(name+' wrong rejection '+str(exc))
        NEG.append(name)
        print('REJECT', name, '-', expected)
        return
    except Exception as exc:
        raise RuntimeError(name+' unexpected exception '+str(exc)) from exc
    raise RuntimeError('accepted '+name)


def negative_tables(table, trans, samples, h_block):
    reject('invalid anchor', 'red mask', check_pattern, 3, 3, 4)
    reject('unlinked red pair', 'unlinked red edges', check_pattern, 5,
           bit(0,1)|bit(1,2)|bit(2,3)|bit(3,4), bit(0,1)|bit(3,4))
    reject('illegal Ore factor', 'Ore edge', allowed_edge, 3, 3, 1, 2)
    reject('negative record', 'multiplier', expand,table,trans,samples,['O -1 2 1 1 0 1'],(),2)
    reject('unconditional interval', 'interval required', expand,table,trans,samples,
           ['L 2 2 1 1'],(),2)
    reject('wrong roots', 'root colours', square, defaultdict(int), 'S', 1,
           ['2','1.3.3.1','1.3.2.1'])
    reject('excess positions', 'flag size', square,defaultdict(int),'S',1,['3','2.75.75.1'])
    reject('zero square entry', 'zero coordinate', square,defaultdict(int),'S',1,['1','1.1.1.0'])
    reject('bad interval gap', 'interval coverage',check_ranges,PARAMETERS[1:])
    reject('missing last block', 'final interval',check_ranges,PARAMETERS[:-1])
    reject('large mixture', 'denominator mixture',check_ranges,[(500,1250,0,1000,600,500)])
    reject('negative centre', 'centre range',check_ranges,[(500,1250,1000,500,250,250)])
    reject('negative residual','negative coefficient',check_counts,'X',[0,-1],{0},2,True,1)
    reject('wrong equality locus','equality support',check_counts,'X',[1,1],{0},2,True,1)
    reject('defect too small','residual margin',check_counts,'X',[1,1],set(),2,False,1)
    reject('nonintegral target','nonintegral scale',integer,F(3,2))
    # Actual H certificate with the unit-edge Ore multiplier increased.
    head, first, rest = h_block.strip().split('\n',2)
    v = int(head.split()[1])
    row = first.split()
    need(row[0] == 'O' and row[2:] == ['2','1','1','0','1'], 'mutation location')
    row[1] = str(int(row[1])+v)
    res,_ = expand(table,trans,samples,[' '.join(row)]+rest.splitlines(),(),v)
    reject('changed Ore multiplier','negative coefficient',check_counts,'X',res,set(),v,True,10**8)


def negative_controls():
    reject('excessive threshold', 'defect conversion', extract_bounds, alpha=F(1,10**98))
    reject('insufficient concentration', 'degree deviations', extract_bounds, alpha=F(1,10**143))
    reject('too tight a core', 'complete core sizes', extract_bounds, beta=Z)
    reject('oversized Hall complement', 'protected old link survives', island_bounds, beta=F(1,10**14))
    reject('undercharged crossing', 'forced crossing quadratic', island_bounds, force=HALF)
    reject('undercharged reach', 'joint reach charge', island_bounds, loss=F(2,3))
    reject('loose charge', 'blocked colors upper', parity_bounds, loss=F(7,10))
    reject('short walk', 'arrival tail', walk_bounds, t=10**100)
    reject('high activation', 'proposal conflicts', walk_bounds, act=F(1,DEPTH))
    reject('late opening', 'endpoint load', walk_bounds, theta=ALPHA)
    reject('tiny degree', 'main list loss', walk_bounds, n=10**160)
    reject('unabsorbed outside', 'unabsorbed full pair', check_crossing,100,(50,0,50,0,0),{0,2})
    reject('false full flag', 'spurious full part', check_crossing,100,(48,0,0,0,0),{0})
    reject('excess exterior incidence','exterior over capacity',check_crossing,100,(50,50,1,0,0),set())
    reject('illegal Ore sum','Ore bound',audit_coloring,F(7,2),{(0,i) for i in range(1,8)},{},False)
    c = parts(sizes(6))
    g = links(c)
    x, y, a, b = c[0][0], c[1][0], c[4][0], c[2][0]
    middle = edge(x, y)
    h = g-{middle}
    e, f = edge(a, x), edge(y, b)
    j = edge(c[4][1], x)
    reject("missing assignment", "unpainted edge", audit_coloring, 6, h, {})
    reject("phantom assignment", "painted nonedge", audit_coloring, 6, h, {middle: 1}, False)
    reject("one color past K", "palette violation", audit_coloring, 6, h, {e: palette(6)}, False)
    reject("repeat on star", "equal colors meet", audit_coloring, 6, h, {e: 1, j: 1}, False)
    reject("repeat over restored link", "equal colors see a link", audit_coloring,
           6, g, {e: 1, f: 1}, False)
    reject("spurious clique lower bound", "nonclique", check_clique, h, {e, f})
    reject("bridge in ordinary pair", "pair outside ordinary edges", check_pairs,
           h | {edge(x, 99)}, h, [(edge(x, 99), f)])
    reject("flank duplication", "reused flanking edge", check_pairs, h, h, [(e, f), (j, f)])
    reject("incident flanks", "pair shares endpoint", check_pairs, h, h, [(e, j)])
    for tag, chord in (("middle", middle), ("left chord", edge(a, y)),
                       ("right chord", edge(x, b)), ("outer chord", edge(a, b))):
        reject(tag, "pair has cross edge", check_pairs, h | {chord}, h, [(e, f)])
    reject("imaginary hole", "matched present edge", check_hole_matching, {middle}, [e])
    reject("center collision", "matched holes intersect", check_hole_matching,
           {e, middle}, [e, middle])
    reject("uncovered second defect", "hole matching not maximal", check_hole_matching,
           {e, f}, [e])
    reject("crossing prematurely frozen", "wrong frozen domain", completed,
           6, h | {edge(x, 99)}, c, {edge(x, 99): 0}, [])
    reject("three rows two colors", "Hall obstruction", representatives,
           {1: {1, 2}, 2: {1, 2}, 3: {1, 2}, 4: {3, 4}})
    for n in (6, 8):
        args = island_first(n)
        reject("islands first "+str(n), "frozen clique loses too many colors",
               check_frozen_clique, *args)
    for n in (5, 7):
        args = boundary_first(n)
        reject("boundary first "+str(n), "frozen clique loses too many colors",
               check_frozen_clique, *args)
    need(len(NEG) == len(set(NEG)) and len(NEG) >= 25, "negative controls")
    print("Named rejections", len(NEG))


def main():
    certificates()
    extract_bounds()
    island_bounds()
    parity_bounds()
    walk_bounds()
    print("Exact constant checks passed at degree threshold 10^1000")
    arithmetic_sweeps()
    small_graphs()
    additions()
    profile_tests()
    local_sweeps()
    totals = [0, 0, 0, 0]
    for n in range(4, 9):
        count, savings = baseline_and_holes(n)
        cases = perturbations(n)
        pairs = sum(p for _, p in cases)
        for i, value in enumerate((count, savings, len(cases), pairs)):
            totals[i] += value
        print("Degree", n, "palette", palette(n), "optimal single deletions", count,
              "savings", savings, "other completions", len(cases), "pairs", pairs)
    print("Totals", *totals)
    need(totals == [232, 727, 46, 151], "fixture coverage")
    negative_controls()
    print("PASS")



CERT_DIGEST = "b8a8f69170635b9d7402dea4b36599a4ffd57e9b215af653d56b3fdf607b8931"


def split_blocks(raw):
    blocks = []
    cur = []
    for line in raw.splitlines(True):
        if line.startswith(("H ", "P ")) and cur:
            blocks.append("".join(cur))
            cur = [line]
        else:
            cur.append(line)
    if cur:
        blocks.append("".join(cur))
    need(len(blocks) == 5, "certificate block count")
    return tuple(blocks)


def load_certificate():
    path = Path(__file__).resolve().parent.joinpath("certificate_ore.txt")
    raw = path.read_text(encoding="utf-8")
    need(sha256(raw.encode("utf-8")).hexdigest() == CERT_DIGEST, "certificate digest")
    return split_blocks(raw)


if __name__ == "__main__":
    main()
