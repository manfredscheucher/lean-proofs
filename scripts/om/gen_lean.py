#!/usr/bin/env python3
"""Generate the Lean catalog files of the oriented matroid catalog (rank 3) from the JSON data.

Input: data/om/rank3_n{N}.json (enum_rank3.py). Only the integer vectors go to Lean; Lean
computes the signs from the determinants itself (`OrientedMatroids.Rank3.chiOf`). Output:

* CombinatorialGeometry/OrientedMatroids/Catalog/Rank3N{N}.lean: the vector lists `c0, c1, ...`
  (one per class, in JSON order), the list `all`, and the kernel check `nonzero` (every class has
  a triple with nonzero determinant);
* if there are more than CHUNK classes: the classes go to Catalog/Rank3N{N}C{k}.lean (CHUNK
  each, keeps the elaboration per file small), and Rank3N{N}.lean collects them.

Usage: gen_lean.py [--chunk CHUNK] N...
"""
import argparse
import json
import os

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
DATA = os.path.join(ROOT, "data", "om")
LEAN = os.path.join(ROOT, "CombinatorialGeometry", "OrientedMatroids", "Catalog")

HEADER = """/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
"""


def vecs(V):
    return "[" + ", ".join(f"({x}, {y}, {z})" for x, y, z in V) + "]"


def classes_file(n, mod, first, classes, doc):
    f = [HEADER, "import OrientedMatroids.Rank3\n\n", doc, f"namespace OrientedMatroids.Catalog.{mod}\n\n",
         "open OrientedMatroids.Rank3\n\n"]
    names = [f"c{first + k}" for k in range(len(classes))]
    for name, c in zip(names, classes):
        f.append(f"def {name} : List V3 := {vecs(c['vectors'])}\n")
    f.append("\n/-- The classes of this file. -/\n")
    f.append("def all : List (List V3) := [" + ", ".join(names) + "]\n\n")
    f.append("/-- Kernel check: every class has a triple with nonzero determinant. -/\n")
    f.append(f"theorem nonzero : ∀ vs ∈ all, ∃ a, chiOf {n} vs a ≠ 0 :=\n"
             f"  nonzero_of_allL (by decide +kernel)\n\n")
    f.append(f"end OrientedMatroids.Catalog.{mod}\n")
    open(os.path.join(LEAN, f"{mod}.lean"), "w").write("".join(f))


def gen(n, chunk):
    d = json.load(open(os.path.join(DATA, f"rank3_n{n}.json")))
    assert d["n"] == n and d["rank"] == 3
    cl = d["classes"]
    m = len(cl)
    what = f"""integer vectors in `ℤ³` of the {m} isomorphism classes of simple rank-3
chirotopes on {n} elements"""
    src = "Generated from `data/om/rank3_n{n}.json` by `scripts/om/gen_lean.py`.".format(n=n)
    if m <= chunk:
        doc = f"""/-!
# Catalog: rank 3, {n} elements

The {what}, one list `cᵢ` per class (`OrientedMatroids.Rank3.chiOf`).
{src}
-/

"""
        classes_file(n, f"Rank3N{n}", 0, cl, doc)
        return 1
    parts = [(i, cl[i:i + chunk]) for i in range(0, m, chunk)]
    for k, (i, part) in enumerate(parts):
        doc = f"""/-!
# Catalog: rank 3, {n} elements, classes `c{i}` to `c{i + len(part) - 1}`

Part {k} of the {what} (`OrientedMatroids.Catalog.Rank3N{n}`).
{src}
-/

"""
        classes_file(n, f"Rank3N{n}C{k}", i, part, doc)
    mods = [f"Rank3N{n}C{k}" for k in range(len(parts))]
    flat = ",\n    ".join(", ".join(f"{mod}.all" for mod in mods[i:i + 5]) for i in range(0, len(mods), 5))
    f = [HEADER] + [f"import OrientedMatroids.Catalog.{mod}\n" for mod in mods]
    f.append(f"""
/-!
# Catalog: rank 3, {n} elements

The {what}, collected from the parts `Rank3N{n}C0`, …, `Rank3N{n}C{len(parts) - 1}`.
{src}
-/

namespace OrientedMatroids.Catalog.Rank3N{n}

open OrientedMatroids.Rank3

/-- All classes, in the order of the JSON file. -/
def all : List (List V3) :=
  List.flatten [{flat}]

theorem nonzero : ∀ vs ∈ all, ∃ a, chiOf {n} vs a ≠ 0 := by
  intro vs h
  obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with {" | ".join("rfl" for _ in mods)}
""")
    f.append("\n".join(f"  · exact {mod}.nonzero vs h" for mod in mods))
    f.append(f"\n\nend OrientedMatroids.Catalog.Rank3N{n}\n")
    open(os.path.join(LEAN, f"Rank3N{n}.lean"), "w").write("".join(f))
    return len(parts)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ns", type=int, nargs="+")
    ap.add_argument("--chunk", type=int, default=500)
    a = ap.parse_args()
    for n in a.ns:
        print(n, gen(n, a.chunk), "file(s)")


if __name__ == "__main__":
    main()
