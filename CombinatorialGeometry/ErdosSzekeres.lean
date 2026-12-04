/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.Paths
import ErdosSzekeres.CupCap
import ErdosSzekeres.Signotope
import ErdosSzekeres.Points
import ErdosSzekeres.Tight
import ErdosSzekeres.Chains
import ErdosSzekeres.LowerBound

/-!
# Erdős–Szekeres theorems

* `Paths`: monotone paths in 2-coloured ordered complete graphs, `r * s + 1` (tight), and
  Erdős–Szekeres for sequences.
* `CupCap`: the cup–cap theorem for 2-colourings of triples, `C(k+l-4, k-2) + 1`.
* `Signotope`: 3-signotopes, cups have all triples equal; a signotope on `C(2n-4, n-2) + 1`
  elements is constant on `n` elements.
* `Points`: point sets in general position, the Erdős–Szekeres theorem
  `g(n) ≤ C(2n-4, n-2) + 1`.
* `Tight`: tightness of the cup–cap bound (point sets and colourings).
* `Chains`: points in convex position split into a cup and a cap.
* `LowerBound`: the Erdős–Szekeres (1961) construction, `g(n) ≥ 2^(n-2) + 1`.
-/
