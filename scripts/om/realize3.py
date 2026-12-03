"""Integer realizations of rank-3 chirotopes (used by enum_rank3.py).

`realize(n, chi, rng, tries)`: integer vectors v_i in Z^3 with sign det(v_a, v_b, v_c) =
chi(a, b, c) for all a < b < c (chi: dict on ordered triples), checked exactly (integer
arithmetic), or None.

Method: insert the elements one after the other. For a new element e the conditions
sign det(v_a, v_b, w) = chi(a, b, e) are linear in w: equalities define a subspace, the strict
ones an open polyhedral cone in it. A point of the cone is found exactly (extreme rays from cross
products), then a short integer vector in the cone is searched by rounding. If the cone is empty
for the current partial realization, the run restarts with another element order and other random
choices.
"""
import itertools
import math
from math import gcd


def sign(x):
    return (x > 0) - (x < 0)


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def det3(u, v, w):
    return dot(cross(u, v), w)


def prim(v):
    g = 0
    for x in v:
        g = gcd(g, x)
    return tuple(x // g for x in v) if g else tuple(v)


def chi3(chi, a, b, c):
    return chi.get((a, b, c), 0)


def check(n, chi, V):
    for a, b, c in itertools.combinations(range(n), 3):
        if sign(det3(V[a], V[b], V[c])) != chi3(chi, a, b, c):
            return False
    return True


def nullspace_basis(eqs):
    """Integer basis of {w in Z^3 : n . w = 0 for n in eqs} (eqs: integer vectors)."""
    eqs = [prim(e) for e in eqs if any(e)]
    if not eqs:
        return [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    n0 = eqs[0]
    # rank of eqs
    for e in eqs[1:]:
        c = cross(n0, e)
        if any(c):
            # rank >= 2: the line spanned by c; rank 3 if some eq is not orthogonal to c
            c = prim(c)
            if any(dot(c, f) for f in eqs):
                return []
            return [c]
    # rank 1: plane orthogonal to n0; a short basis via the unit vectors
    cands = [prim(cross(n0, u)) for u in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    cands = [c for c in cands if any(c)]
    cands.sort(key=lambda c: sum(x * x for x in c))
    b1 = cands[0]
    for c in cands[1:]:
        if any(cross(b1, c)):
            return [b1, c]
    raise AssertionError


def interior_point(cs, d, rng):
    """A rational point t in R^d with c . t > 0 for all c in cs (integer vectors), or None."""
    if not cs:
        return tuple(rng.choice([-1, 1]) * rng.randint(1, 3) for _ in range(d))
    if d == 1:
        for t in [(1,), (-1,)]:
            if all(c[0] * t[0] > 0 for c in cs):
                return t
        return None
    if d == 2:
        rays = []
        for c in cs:
            for r in [(-c[1], c[0]), (c[1], -c[0])]:
                if all(dot(r, e) >= 0 for e in cs):
                    rays.append(r)
        cands = rays + [c for c in cs]
    else:
        rays = []
        for c, e in itertools.combinations(cs, 2):
            r = cross(c, e)
            if not any(r):
                continue
            for rr in [r, tuple(-x for x in r)]:
                if all(dot(rr, f) >= 0 for f in cs):
                    rays.append(prim(rr))
        cands = rays + list(cs)
    if not rays:
        # closure has no extreme ray: try the constraint normals and their sums
        s = tuple(sum(c[i] for c in cs) for i in range(d))
        for t in cands + [s]:
            if all(dot(c, t) > 0 for c in cs):
                return t
        return None
    rays = list(set(rays))
    for _ in range(4):
        w = [rng.randint(1, 4) for _ in rays]
        # normalize rays to comparable length before combining
        t = [0.0] * d
        for wi, r in zip(w, rays):
            ln = math.sqrt(sum(x * x for x in r))
            for i in range(d):
                t[i] += wi * r[i] / ln
        cand = shorten(t, cs)
        if cand is not None:
            return cand
    tot = tuple(sum(r[i] for r in rays) for i in range(d))
    if all(dot(c, tot) > 0 for c in cs):
        return tot
    return None


def shorten(t, cs):
    """A short integer vector near the direction t satisfying all c . x > 0, or None."""
    m = max(abs(x) for x in t)
    if m == 0:
        return None
    for k in [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128, 256, 1024, 4096, 65536, 2 ** 20, 2 ** 30]:
        x = tuple(round(k * v / m) for v in t)
        if any(x) and all(dot(c, x) > 0 for c in cs):
            return prim(x)
    return None


def insert(V, order_done, e, chi, rng):
    eqs, strict = [], []
    for a, b in itertools.combinations(order_done, 2):
        nrm = cross(V[a], V[b])
        s = chi3(chi, a, b, e)
        if s == 0:
            eqs.append(nrm)
        else:
            strict.append(tuple(s * x for x in nrm))
    B = nullspace_basis(eqs)
    if not B:
        return None
    d = len(B)
    # c . (B t) = (B^T c) . t
    cs = [tuple(dot(c, b) for b in B) for c in strict]
    if any(not any(c) for c in cs):
        return None
    t = interior_point(cs, d, rng)
    if t is None:
        return None
    w = prim(tuple(sum(t[i] * B[i][k] for i in range(d)) for k in range(3)))
    return w


def find_basis(n, chi, rng):
    triples = [t for t in itertools.combinations(range(n), 3) if chi3(chi, *t) != 0]
    return rng.choice(triples)


def realize(n, chi, rng, tries):
    for attempt in range(tries):
        a, b, c = find_basis(n, chi, rng)
        s = chi3(chi, a, b, c)
        V = {a: (1, 0, 0), b: (0, 1, 0), c: (0, 0, s)}
        done = [a, b, c]
        rest = [x for x in range(n) if x not in V]
        # elements with many zeros first (more equalities to honour while there is freedom)
        rng.shuffle(rest)
        if attempt % 2 == 0:
            rest.sort(key=lambda e: -sum(1 for p, q in itertools.combinations(range(n), 2)
                                         if e not in (p, q) and chi3(chi, p, q, e) == 0))
        ok = True
        for e in rest:
            w = insert(V, done, e, chi, rng)
            if w is None:
                ok = False
                break
            V[e] = w
            done.append(e)
        if ok:
            Vl = [V[i] for i in range(n)]
            if check(n, chi, Vl):
                return Vl, attempt + 1
    return None, tries
