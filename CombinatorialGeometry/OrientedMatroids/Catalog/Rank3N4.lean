/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Rank3

/-!
# Catalog: rank 3, 4 elements

The integer vectors in `ℤ³` of the 2 isomorphism classes of simple rank-3
chirotopes on 4 elements, one list `cᵢ` per class (`OrientedMatroids.Rank3.chiOf`).
Generated from `data/om/rank3_n4.json` by `scripts/om/gen_lean.py`.
-/

namespace OrientedMatroids.Catalog.Rank3N4

open OrientedMatroids.Rank3

def c0 : List V3 := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -1, 3)]
def c1 : List V3 := [(1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1)]

/-- The classes of this file. -/
def all : List (List V3) := [c0, c1]

/-- Kernel check: every class has a triple with nonzero determinant. -/
theorem nonzero : ∀ vs ∈ all, ∃ a, chiOf 4 vs a ≠ 0 :=
  nonzero_of_allL (by decide +kernel)

end OrientedMatroids.Catalog.Rank3N4
