/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Catalog.Rank3N8C0
import OrientedMatroids.Catalog.Rank3N8C1
import OrientedMatroids.Catalog.Rank3N8C2
import OrientedMatroids.Catalog.Rank3N8C3
import OrientedMatroids.Catalog.Rank3N8C4
import OrientedMatroids.Catalog.Rank3N8C5
import OrientedMatroids.Catalog.Rank3N8C6
import OrientedMatroids.Catalog.Rank3N8C7
import OrientedMatroids.Catalog.Rank3N8C8
import OrientedMatroids.Catalog.Rank3N8C9

/-!
# Catalog: rank 3, 8 elements

The integer vectors in `ℤ³` of the 4890 isomorphism classes of simple rank-3
chirotopes on 8 elements, collected from the parts `Rank3N8C0`, …, `Rank3N8C9`.
Generated from `data/om/rank3_n8.json` by `scripts/om/gen_lean.py`.
-/

namespace OrientedMatroids.Catalog.Rank3N8

open OrientedMatroids.Rank3

/-- All classes, in the order of the JSON file. -/
def all : List (List V3) :=
  List.flatten [Rank3N8C0.all, Rank3N8C1.all, Rank3N8C2.all, Rank3N8C3.all, Rank3N8C4.all,
    Rank3N8C5.all, Rank3N8C6.all, Rank3N8C7.all, Rank3N8C8.all, Rank3N8C9.all]

theorem nonzero : ∀ vs ∈ all, ∃ a, chiOf 8 vs a ≠ 0 := by
  intro vs h
  obtain ⟨l, hl, h⟩ := List.mem_flatten.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Rank3N8C0.nonzero vs h
  · exact Rank3N8C1.nonzero vs h
  · exact Rank3N8C2.nonzero vs h
  · exact Rank3N8C3.nonzero vs h
  · exact Rank3N8C4.nonzero vs h
  · exact Rank3N8C5.nonzero vs h
  · exact Rank3N8C6.nonzero vs h
  · exact Rank3N8C7.nonzero vs h
  · exact Rank3N8C8.nonzero vs h
  · exact Rank3N8C9.nonzero vs h

end OrientedMatroids.Catalog.Rank3N8
