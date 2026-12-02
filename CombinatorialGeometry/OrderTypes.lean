/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Basic
import OrderTypes.Warren
import OrderTypes.UpperBound
import OrderTypes.Counting
import OrderTypes.Wedge
import OrderTypes.Frame
import OrderTypes.Construction
import OrderTypes.Boxes
import OrderTypes.Assembly
import OrderTypes.Theorem1
import OrderTypes.Perles
import OrderTypes.Chirotope3
import OrderTypes.MinNonreal.Main

/-!
# Order types

* `Basic`: orientation, chirotope, (labeled) order types, grid order types.
* `Theorem1`: Theorem 1 of M. Scheucher, *Many Order Types on Integer Grids of Polynomial
  Size*, https://arxiv.org/abs/2007.15334: `n^{4n+o(n)}` non-degenerate order types on the
  integer grid of size `3n⁴ × 3n⁴`. The lower bound (the construction: `Counting`, `Wedge`,
  `Frame`, `Construction`, `Boxes`, `Assembly`) is proved; the upper bound (`UpperBound`) is
  derived from Warren's bound `OrderTypes.warren_bound` (`Warren`), whose proof is `sorry`.
* `Perles`: the Perles configuration (Grünbaum, *Convex Polytopes*, pp. 93–94), a degenerate
  order type of 9 points that is realizable but not with rational coordinates.
* `Chirotope3`, `MinNonreal`: abstract rank-3 chirotopes; the Bokowski–Sturmfels chirotopes
  `χ_l` (Math. Z. 200 (1989) 583–589), for odd `l ≥ 5` uniform, not realizable by points, with
  all proper restrictions realizable (`MinNonreal.bsChirotope_minimal`,
  `MinNonreal.infinite_minimal_nonrealizable`).
-/
