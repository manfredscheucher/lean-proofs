/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Basic
import OrientedMatroids.Rank3
import OrientedMatroids.Catalog
import OrientedMatroids.Finschi
import OrientedMatroids.Realizable
import OrientedMatroids.SmallRank3

/-!
# Oriented matroids

* `Basic`: chirotopes of rank `r` on `n` elements (Richter-Gebert–Ziegler axioms),
  realizability, isomorphism (relabeling, reorientation, global sign), simple chirotopes.
* `Rank3`: the chirotope `chiOf` of integer vectors in `ℤ³` (signs of the determinants).
* `Realizable`: realizable rank-3 sign maps (not identically zero) are chirotopes.
* `Catalog`: one integer vector configuration per class of simple rank-3 chirotopes on
  `n ≤ 8` elements (our enumeration, `scripts/om/enum_rank3.py`).
* `Finschi`: completeness of the catalog (axiom `finschi_rank3_complete`, TODO: prove).
* `SmallRank3`: every catalog class is a chirotope; every simple rank-3 chirotope on at most
  8 elements is realizable (Goodman–Pollack 1980).
-/
