/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrientedMatroids.Finschi
import OrientedMatroids.Realizable

/-!
# Every simple oriented matroid of rank 3 on at most 8 elements is realizable

J. E. Goodman, R. Pollack, *Proof of Grünbaum's conjecture on the stretchability of certain
arrangements of pseudolines*, Journal of Combinatorial Theory, Series A 29 (1980), 385–390:
every arrangement of `8` pseudolines in the projective plane, simple or not, is stretchable.
In the language of chirotopes (via the topological representation theorem): every rank-3
oriented matroid on at most `8` elements is realizable, including the degenerate (non-uniform)
ones.

Proof here: the catalog is complete (the axiom `finschi_rank3_complete`), every catalog class is
the chirotope of integer vectors (`Rank3.chiOf`, realizable by definition), and realizability is
invariant under isomorphism (`Realizable.of_isomorphic`).

Not yet covered: non-simple chirotopes (loops, parallel elements); they reduce to simple ones by
deleting loops and parallel copies (TODO).
-/

namespace OrientedMatroids

open Rank3

/-- Every class of the rank-3 catalog is a chirotope. -/
theorem catalog_rank3_isChirotope {n : ℕ} : ∀ vs ∈ Catalog.rank3 n, IsChirotope (chiOf n vs) :=
  fun vs hvs => (realizable_chiOf vs).isChirotope (Catalog.rank3_nonzero vs hvs)

/-- **Goodman–Pollack** (simple case): every simple chirotope of rank 3 on `n ≤ 8` elements,
uniform or not, is realizable. -/
theorem realizable_rank3_of_simple {n : ℕ} (hn : n ≤ 8) {χ : SignMap 3 n} (hχ : IsChirotope χ)
    (hs : Simple χ) : Realizable χ := by
  obtain ⟨vs, -, hiso⟩ := finschi_rank3_complete hn hχ hs
  exact Realizable.of_isomorphic hiso (realizable_chiOf vs)

end OrientedMatroids
