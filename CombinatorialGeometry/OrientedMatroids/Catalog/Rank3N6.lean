/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Rank3

/-!
# Catalog: rank 3, 6 elements

The integer vectors in `ℤ³` of the 17 isomorphism classes of simple rank-3
chirotopes on 6 elements, one list `cᵢ` per class (`OrientedMatroids.Rank3.chiOf`).
Generated from `data/om/rank3_n6.json` by `scripts/om/gen_lean.py`.
-/

namespace OrientedMatroids.Catalog.Rank3N6

open OrientedMatroids.Rank3

def c0 : List V3 := [(1, 0, 0), (1, 2, -2), (-3, 2, -1), (1, -1, 2), (0, 1, 0), (0, 0, 1)]
def c1 : List V3 := [(-1, 2, 3), (-4, 9, 16), (1, 0, 0), (1, -3, -8), (0, 1, 0), (0, 0, -1)]
def c2 : List V3 := [(2, 2, 1), (1, 0, 0), (1, -2, -2), (0, 1, 0), (2, 1, -2), (0, 0, -1)]
def c3 : List V3 := [(-2, 6, 1), (-1, 2, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 3, 1)]
def c4 : List V3 := [(-3, 1, 0), (2, 1, 2), (1, 0, 0), (-14, 3, -2), (0, 1, 0), (0, 0, -1)]
def c5 : List V3 := [(1, 3, 0), (1, 0, 0), (-1, -3, -1), (0, 1, 0), (0, 0, -1), (-5, -8, -1)]
def c6 : List V3 := [(1, 0, 0), (0, 1, 0), (0, 2, 1), (1, -4, 0), (1, 2, 1), (0, 0, 1)]
def c7 : List V3 := [(1, 0, 0), (1, -1, 0), (-1, 0, -1), (0, 1, 0), (0, 0, -1), (-1, -1, -2)]
def c8 : List V3 := [(1, -6, 6), (1, -1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, -1, 2)]
def c9 : List V3 := [(-4, -2, 1), (1, -2, 1), (1, 0, 0), (0, 1, 0), (1, 3, -1), (0, 0, 1)]
def c10 : List V3 := [(-3, -1, 3), (-2, -1, 3), (1, 0, 0), (-5, -1, 6), (0, 1, 0), (0, 0, 1)]
def c11 : List V3 := [(1, 0, 0), (0, 1, 0), (-1, 1, 0), (6, -1, 2), (2, -1, 1), (0, 0, 1)]
def c12 : List V3 := [(0, -2, 1), (1, -2, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 3)]
def c13 : List V3 := [(1, 3, 2), (1, 0, 0), (0, -3, -2), (-1, 0, -2), (0, 1, 0), (0, 0, -1)]
def c14 : List V3 := [(1, -1, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0), (0, 0, 1), (-2, 1, 1)]
def c15 : List V3 := [(0, -1, 1), (1, 0, 0), (3, 1, -1), (2, 1, -1), (0, 1, 0), (0, 0, 1)]
def c16 : List V3 := [(1, 0, 0), (1, 1, 0), (-1, 1, 0), (0, 1, 0), (-1, 2, 0), (0, 0, 1)]

/-- The classes of this file. -/
def all : List (List V3) := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

/-- Kernel check: every class has a triple with nonzero determinant. -/
theorem nonzero : ∀ vs ∈ all, ∃ a, chiOf 6 vs a ≠ 0 :=
  nonzero_of_allL (by decide +kernel)

end OrientedMatroids.Catalog.Rank3N6
