/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import GeometricGraphs.Trees
import GeometricGraphs.Kupitz
import GeometricGraphs.ChainsAntichains
import GeometricGraphs.DavenportSchinzel

/-!
# Geometric graphs

Results of Chapter 1 of S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as
in the manuscript of 16 Dec 2003) that need no planarity.

* `Trees`: a graph is a tree iff it is acyclic with `n - 1` edges (Prop 1.1).
* `Kupitz`: convex geometric graphs without `k + 1` pairwise disjoint edges have at most `k n`
  edges, and `k n` is attained for odd `n ≥ 2k + 1` (Thm 1.9).
* `ChainsAntichains`: a poset on `n` elements is covered by `⌊√n⌋` chains and `⌊√n⌋` antichains
  (Thm 1.12).
* `DavenportSchinzel`: circular Davenport–Schinzel sequences of order 2 on `n` symbols have length
  at most `2n - 2`, which is attained (Lemma 1.16).
-/
