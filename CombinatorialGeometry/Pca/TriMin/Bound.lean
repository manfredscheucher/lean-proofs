/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.LowerBound

/-!
# The lower bound `⌈4n/3⌉` on triangles in digon-free arrangements

`lower_bound_digon_free` gives `4 n ≤ 3 p_3`; in natural numbers this is
`⌈4n/3⌉ = (4n + 2) / 3 ≤ p_3`.
-/

namespace Pca.Arrangement

variable {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ} (A : Arrangement n D)

/-- A digon-free arrangement has at least `⌈4n/3⌉ = (4n + 2) / 3` triangles. -/
theorem ceil_le_p3_of_digon_free (h : A.p 2 = 0) : (4 * n + 2) / 3 ≤ A.p 3 := by
  have := A.lower_bound_digon_free h
  omega

end Pca.Arrangement
