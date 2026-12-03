#!/usr/bin/env python3
"""Parse the downloaded pages of L. Finschi's Catalog of Oriented Matroids.

Input: the HTML pages https://finschi.com/math/om/?p=catom&card=N&rank=R saved as
`catom_N_R.html` (and `..._nondeg.html` for the uniform filter) in the directory given as
first argument (default: ~/github/research/_private/literature/finschi).

Output (stdout, or the file given with -o): one line per isomorphism class,
`N R INDEX SIGNS`, where SIGNS lists chi on the R-subsets in the order of the page header
(checked to be the colex order of the sorted R-subsets of {0, ..., N-1}).

Usage: finschi_parse.py [DIR] --card N --rank R [--nondeg] [-o FILE]
"""
import argparse
import html
import itertools
import os
import re
import sys


def colex(n, r):
    subs = list(itertools.combinations(range(n), r))
    subs.sort(key=lambda s: tuple(reversed(s)))
    return subs


def parse(path, n, r):
    text = open(path, encoding="latin-1").read()
    text = html.unescape(re.sub(r"<[^>]+>", "\n", text))
    lines = [l.strip() for l in text.splitlines()]
    m = re.search(r"List of the (\d+)\s+(?:non-degenerate \(uniform\)\s+)?representatives? of IC\(%d,%d\)" % (n, r), text)
    if not m:
        sys.exit(f"{path}: no list header")
    count = int(m.group(1))
    m_rows = len(colex(n, r))
    start = next(i for i, l in enumerate(lines) if l.startswith("List of the"))
    first = next(i for i in range(start, len(lines)) if lines[i].startswith("IC("))
    header = [l for l in lines[start:first] if re.fullmatch(r"\d{%d}" % m_rows, l)]
    if len(header) != r:
        sys.exit(f"{path}: expected {r} header rows, got {len(header)}")
    cols = [tuple(int(header[k][c]) - 1 for k in range(r)) for c in range(m_rows)]
    if cols != colex(n, r):
        sys.exit(f"{path}: header order is not colex")
    out = []
    for l in lines:
        mm = re.fullmatch(r"IC\(\s*%d\s*,\s*%d\s*,\s*(\d+)\)\s*=\s*([-+0]+)" % (n, r), l)
        if mm:
            idx, signs = int(mm.group(1)), mm.group(2)
            if len(signs) != m_rows:
                sys.exit(f"{path}: IC({n},{r},{idx}) has {len(signs)} signs")
            out.append((idx, signs))
    if [i for i, _ in out] != list(range(1, count + 1)):
        sys.exit(f"{path}: indices are not 1..{count}")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("dir", nargs="?",
                    default=os.path.expanduser("~/github/research/_private/literature/finschi"))
    ap.add_argument("--card", type=int, required=True)
    ap.add_argument("--rank", type=int, required=True)
    ap.add_argument("--nondeg", action="store_true")
    ap.add_argument("-o")
    a = ap.parse_args()
    name = f"catom_{a.card}_{a.rank}" + ("_nondeg" if a.nondeg else "") + ".html"
    rows = parse(os.path.join(a.dir, name), a.card, a.rank)
    f = open(a.o, "w") if a.o else sys.stdout
    for idx, s in rows:
        print(a.card, a.rank, idx, s, file=f)


if __name__ == "__main__":
    main()
