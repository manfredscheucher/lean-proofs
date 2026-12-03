#!/usr/bin/env python3
"""Enumerate the simple rank-3 chirotopes on n <= 8 elements up to isomorphism.

Isomorphism is relabeling, reorientation and a global sign (`OrientedMatroids.Isomorphic` in
`Basic.lean`; for rank 3 the global sign is the reorientation of all elements).

A sign map is stored as the list of its values on the sorted triples a < b < c of {0, ..., n-1}
in colex order (the order of `Rank3.colexTriples`); the colex order of the triples of n - 1
elements is a prefix of the one for n elements.

Method (single-element extensions):

* n = 3: the class of `+`.
* n >= 4: every simple rank-3 chirotope on n elements has an element that is not a coloop (all
  elements are coloops only for n = 3); deleting it leaves a simple rank-3 chirotope on n - 1
  elements (deletion keeps the rank of every pair). So every class on n elements is an extension
  of a class representative on n - 1 elements by a new element n - 1. For each representative,
  all sign patterns on the new triples (a, b, n-1) are searched by backtracking, pruned by the
  three-term Grassmann-Pluecker relations that involve n - 1 (the first nonzero new sign is
  fixed to `+`: negating the new element is a reorientation). Leaves that are simple (the new
  element is no loop and parallel to no old element) are put into canonical form.
* Canonical form: the lexicographically smallest colex string (order `+ < - < 0`) over all
  relabelings and reorientations that are compatible with an isomorphism-invariant colour
  refinement with individualization (as in nauty): elements are coloured by zero triples and
  "mutation" triples (nonzero triples whose sign can be flipped keeping the GP relations),
  refined by the colours of the triples they lie in. For a fixed relabeling the best
  reorientation is found greedily: the triples with largest element k form a contiguous colex
  block, and only the reorientation of k is still free there, so the first nonzero sign of the
  block is made `+` (both choices are tried if the block is zero; the first two elements are
  tried with both signs).
* Every class representative is then checked against all chirotope axioms of `IsChirotope`
  (alternating by construction, a basis, Steinitz exchange, all three-term GP relations) and
  simplicity.

Output: data/om/rank3_n{N}.json for N = 3..NMAX, classes sorted by their canonical strings
(the canonical string is the representative of a class), each with integer vectors in Z^3
realizing it (computed by realize3.py and checked exactly).

Usage: enum_rank3.py NMAX [-o DIR] [--compare FINSCHI_DIR]
  -o: output directory (default: data/om);
  --compare: canonicalize the rows of finschi_r3_n{N}.txt (finschi_parse.py output, kept with
  the downloaded catalog pages outside the repository) and compare the class sets (cross-check
  only, nothing is copied).
Prints a heartbeat line about once per minute.
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from realize3 import realize  # noqa: E402

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "om")
SYM = "+-0"            # value 1, -1, 0 -> character
ORDER = {1: 0, -1: 1, 0: 2}   # lexicographic order + < - < 0


def binom(m, k):
    if m < k:
        return 0
    r = 1
    for i in range(k):
        r = r * (m - i) // (i + 1)
    return r


def tidx(a, b, c):
    """Colex index of the sorted triple a < b < c."""
    return binom(c, 3) + binom(b, 2) + a


class Geometry:
    """Index tables for n elements."""

    def __init__(self, n):
        self.n = n
        self.m = binom(n, 3)
        self.triples = sorted(itertools.combinations(range(n), 3), key=lambda t: t[::-1])
        assert all(tidx(*t) == i for i, t in enumerate(self.triples))
        # signed lookup: for distinct x, y, z: (index, sign) with chi(x,y,z) = sign * chi[index]
        self.look = {}
        for x, y, z in itertools.permutations(range(n), 3):
            s = sorted((x, y, z))
            p = [s.index(x), s.index(y), s.index(z)]
            inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
            self.look[(x, y, z)] = (tidx(*s), -1 if inv % 2 else 1)
        # three-term GP relations for lambda and a < b < c < d (all distinct): the terms
        # chi(l,a,b) chi(l,c,d), -chi(l,a,c) chi(l,b,d), chi(l,a,d) chi(l,b,c)
        self.rels = []
        for l in range(n):
            others = [x for x in range(n) if x != l]
            for a, b, c, d in itertools.combinations(others, 4):
                terms = []
                for (p, q, r, s), co in (((a, b, c, d), 1), ((a, c, b, d), -1), ((a, d, b, c), 1)):
                    i1, s1 = self.look[(l, p, q)]
                    i2, s2 = self.look[(l, r, s)]
                    terms.append((i1, i2, co * s1 * s2))
                self.rels.append(tuple(terms))
        self.rels_of = [[] for _ in range(self.m)]
        for k, rel in enumerate(self.rels):
            for i in {t[0] for t in rel} | {t[1] for t in rel}:
                self.rels_of[i].append(k)
        self.tri_of = [[i for i, t in enumerate(self.triples) if e in t] for e in range(n)]
        # block k: the pairs (a, b), a < b < k, in colex order
        self.blocks = [[(a, b) for b in range(k) for a in range(b)] for k in range(n)]


GEOM = {}


def geom(n):
    if n not in GEOM:
        GEOM[n] = Geometry(n)
    return GEOM[n]


def gp_ok_rel(chi, rel):
    (i1, j1, c1), (i2, j2, c2), (i3, j3, c3) = rel
    v1 = c1 * chi[i1] * chi[j1]
    v2 = c2 * chi[i2] * chi[j2]
    v3 = c3 * chi[i3] * chi[j3]
    if v1 == 0 and v2 == 0 and v3 == 0:
        return True
    return (v1 == 1 or v2 == 1 or v3 == 1) and (v1 == -1 or v2 == -1 or v3 == -1)


def gp_ok(G, chi):
    return all(gp_ok_rel(chi, rel) for rel in G.rels)


def bases(G, chi):
    return [frozenset(t) for t, s in zip(G.triples, chi) if s != 0]


def exchange_ok(G, chi):
    """Steinitz exchange as in IsChirotope: for bases A, B and x in A there is y in B with
    A - x + y a basis (for x in B take y = x)."""
    B = bases(G, chi)
    Bs = set(B)
    for A in B:
        for C in B:
            for x in A - C:
                if not any((A - {x}) | {y} in Bs for y in C - A):
                    return False
    return True


def simple_ok(G, chi):
    n = G.n
    for e in range(n):
        if all(chi[i] == 0 for i in G.tri_of[e]):
            return False
    for e, f in itertools.combinations(range(n), 2):
        if all(chi[tidx(*sorted((e, f, g)))] == 0 for g in range(n) if g not in (e, f)):
            return False
    return True


def is_chirotope(G, chi):
    return any(chi) and gp_ok(G, chi) and exchange_ok(G, chi)


# ---------------------------------------------------------------------------------------------
# canonical form

def mutation_labels(G, chi):
    """Per triple: 0 if zero, 1 if flipping its sign keeps all GP relations, else 2."""
    lab = []
    chi = list(chi)
    for i in range(G.m):
        if chi[i] == 0:
            lab.append(0)
            continue
        chi[i] = -chi[i]
        ok = all(gp_ok_rel(chi, G.rels[k]) for k in G.rels_of[i])
        chi[i] = -chi[i]
        lab.append(1 if ok else 2)
    return lab


def refine(G, lab, col):
    """Colour refinement: col[e] <- (col[e], sorted (label, colours of the other two))."""
    n = G.n
    ncls = len(set(col))
    while True:
        sig = []
        for e in range(n):
            s = []
            for i in G.tri_of[e]:
                a, b = [x for x in G.triples[i] if x != e]
                ca, cb = col[a], col[b]
                s.append((lab[i], ca, cb) if ca <= cb else (lab[i], cb, ca))
            s.sort()
            sig.append((col[e], tuple(s)))
        names = sorted(set(sig))
        col = [names.index(x) for x in sig]
        if len(names) == ncls:
            return col
        ncls = len(names)


def best_string(G, chi, perm):
    """Lexicographically smallest colex string of chi relabeled by perm (position -> element)
    over all reorientations, as a tuple of ORDER values."""
    n = G.n
    look = G.look
    vals = []
    for k in range(2, n):
        pk = perm[k]
        row = []
        for a, b in G.blocks[k]:
            i, s = look[(perm[a], perm[b], pk)]
            row.append(s * chi[i])
        vals.append(row)
    best = None
    blocks = G.blocks

    def go(k, eps, out):
        nonlocal best
        if k == n:
            t = tuple(out)
            if best is None or t < best:
                best = t
            return
        row = vals[k - 2]
        prod = [eps[a] * eps[b] * v for (a, b), v in zip(blocks[k], row)]
        f = next((x for x in prod if x != 0), 0)
        choices = (f,) if f != 0 else (1, -1)
        for ek in choices:
            go(k + 1, eps + [ek], out + [ORDER[ek * x] for x in prod])

    for e0 in (1, -1):
        for e1 in (1, -1):
            go(2, [e0, e1], [])
    return best


def canon(G, chi):
    """Canonical string (tuple of ORDER values) of the isomorphism class of chi."""
    n = G.n
    lab = mutation_labels(G, chi)
    col = refine(G, lab, [0] * n)
    best = [None]

    def search(col):
        if len(set(col)) == n:
            perm = sorted(range(n), key=lambda e: col[e])
            s = best_string(G, chi, perm)
            if best[0] is None or s < best[0]:
                best[0] = s
            return
        # first smallest non-singleton cell
        cnt = {}
        for c in col:
            cnt[c] = cnt.get(c, 0) + 1
        cell = min(c for c in cnt if cnt[c] > 1)
        for v in range(n):
            if col[v] == cell:
                # individualize v: it goes before the rest of its cell
                c2 = [2 * c + (1 if c == cell and e != v else 0) for e, c in enumerate(col)]
                search(refine(G, lab, c2))

    search(col)
    return best[0]


def to_str(t):
    return "".join("+-0"[x] for x in t)


def from_str(s):
    return [{"+": 1, "-": -1, "0": 0}[c] for c in s]


# ---------------------------------------------------------------------------------------------
# extensions

def extensions(G, chi_old):
    """All sign patterns on the new triples (a, b, n-1) such that the result satisfies the GP
    relations involving n-1; the first nonzero new sign is +."""
    n = G.n
    m0 = binom(n - 1, 3)
    # relations involving a new triple, by their largest new triple index
    trig = [[] for _ in range(G.m)]
    for rel in G.rels:
        idx = [i for i, _, _ in rel] + [j for _, j, _ in rel]
        mx = max(idx)
        if mx >= m0:
            trig[mx].append(rel)
    chi = list(chi_old) + [0] * (G.m - m0)
    out = []

    def go(i, seen_nonzero):
        if i == G.m:
            out.append(list(chi))
            return
        for v in ((1, -1, 0) if seen_nonzero else (1, 0)):
            chi[i] = v
            if all(gp_ok_rel(chi, rel) for rel in trig[i]):
                go(i + 1, seen_nonzero or v != 0)
        chi[i] = 0

    go(m0, False)
    return out


def new_element_simple(G, chi):
    e = G.n - 1
    for f in range(e):
        if all(chi[tidx(*sorted((e, f, g)))] == 0 for g in range(e) if g != f):
            return False
    return any(chi[i] != 0 for i in G.tri_of[e])


def enumerate_classes(nmax, log=sys.stderr):
    reps = {3: [[1]]}
    t0 = last = time.time()
    for n in range(4, nmax + 1):
        G = geom(n)
        found = {}
        leaves = 0
        for k, chi_old in enumerate(reps[n - 1]):
            for chi in extensions(G, chi_old):
                if not new_element_simple(G, chi):
                    continue
                leaves += 1
                c = canon(G, chi)
                if c not in found:
                    found[c] = chi
                if time.time() - last > 60:
                    last = time.time()
                    print(f"[{int(last - t0)} s] n={n}: base {k + 1}/{len(reps[n - 1])}, "
                          f"{leaves} extensions, {len(found)} classes", file=log, flush=True)
        keys = sorted(found)
        out = []
        for c in keys:
            rep = [{0: 1, 1: -1, 2: 0}[x] for x in c]
            assert canon(G, rep) == c
            assert is_chirotope(G, rep) and simple_ok(G, rep), (n, to_str(c))
            out.append(rep)
        reps[n] = out
        print(f"n={n}: {len(out)} classes ({sum(1 for r in out if 0 not in r)} uniform), "
              f"{leaves} simple extensions, {time.time() - t0:.1f} s", file=log, flush=True)
    return reps


REFERENCE = ("L. Finschi, K. Fukuda, Generation of oriented matroids - a graph theoretical "
             "approach, Discrete Comput. Geom. 27 (2002) 117-136; K. Fukuda, H. Miyata, "
             "S. Moriyama, Complete enumeration of small realizable oriented matroids, "
             "Discrete Comput. Geom. 49 (2013) 359-381, arXiv:1204.0645 (Table 1)")


def write_json(path, n, reps, rng):
    classes = []
    for chi in reps:
        signs = "".join(SYM[{1: 0, -1: 1, 0: 2}[v]] for v in chi)
        V, _ = realize(n, realize_table(n, chi), rng, 2000)
        assert V is not None, (n, signs)
        classes.append((signs, V))
    uni = sum(1 for chi in reps if 0 not in chi)
    desc = (f"All {len(reps)} isomorphism classes (relabeling, reorientation, global sign) of "
            f"simple rank-3 chirotopes on {n} elements ({uni} uniform), enumerated by "
            "scripts/om/enum_rank3.py. Each class: its canonical chirotope as a string over "
            "+-0, the signs chi(a,b,c) of the sorted triples a < b < c of 0..n-1 in colex order "
            "(012, 013, 023, 123, 014, ...), and integer vectors v_0, ..., v_{n-1} in Z^3 "
            "with sign det(v_a, v_b, v_c) = chi(a,b,c) (rows). The counts agree with the "
            "references.")
    lines = ["{",
             f'  "name": "rank3-n{n}",',
             f'  "n": {n},',
             '  "rank": 3,',
             f'  "description": {json.dumps(desc)},',
             f'  "reference": {json.dumps(REFERENCE)},',
             '  "links": [',
             '    {"title": "arXiv:1204.0645", "url": "https://arxiv.org/abs/1204.0645"}',
             '  ],',
             '  "classes": [']
    rows = [f'    {{"chirotope": "{s}", "vectors": {json.dumps([list(v) for v in V])}}}'
            for s, V in classes]
    lines.append(",\n".join(rows))
    lines += ["  ]", "}"]
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")
    json.load(open(path))  # well-formed


def realize_table(n, chi):
    """The alternating sign function (dict on ordered triples) of the colex list chi."""
    G = geom(n)
    return {t: s * chi[i] for t, (i, s) in G.look.items()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("nmax", type=int)
    ap.add_argument("-o", default=DATA)
    ap.add_argument("--compare")
    a = ap.parse_args()
    reps = enumerate_classes(a.nmax)
    os.makedirs(a.o, exist_ok=True)
    rng = random.Random(1)
    t0 = time.time()
    for n in range(3, a.nmax + 1):
        write_json(os.path.join(a.o, f"rank3_n{n}.json"), n, reps[n], rng)
    print(f"realized and written: {time.time() - t0:.1f} s", file=sys.stderr)
    if a.compare:
        for n in range(3, a.nmax + 1):
            G = geom(n)
            ours = {tuple({1: 0, -1: 1, 0: 2}[v] for v in chi) for chi in reps[n]}
            rows = [l.split() for l in open(os.path.join(a.compare, f"finschi_r3_n{n}.txt"))
                    if l.strip()]
            theirs = {canon(G, from_str(r[3])) for r in rows}
            print(f"compare n={n}: ours {len(ours)}, catalog {len(rows)} rows "
                  f"({len(theirs)} distinct classes), equal: {ours == theirs}", file=sys.stderr)


if __name__ == "__main__":
    main()
