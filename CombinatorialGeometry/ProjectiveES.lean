/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Defs
import ProjectiveES.Chart
import ProjectiveES.Succ
import ProjectiveES.Algorithm
import ProjectiveES.Correct
import ProjectiveES.Bridge
import ProjectiveES.Polygon
import ProjectiveES.Main

/-!
# Erdős–Szekeres-type problems in the real projective plane

M. Balko, M. Scheucher, P. Valtr, https://arxiv.org/abs/2203.07518.

* Projective `k`-gons and `k`-holes (Definitions 1, 2) at the chirotope level (`IsPGon`,
  `IsPHole`), equivalent to convex polygons / holes in an affine chart (`isPGon_iff_chart`,
  `isPHole_iff_chart`), and as subsets of `ℝP²` (`ppoly`, `ppoly_inj`).
* The projective counting algorithm (Theorem 9, corrected: four charts per pair of points) built
  on `ConvexCount`, with correctness `projCount_eq`, `projCountEmpty_eq`, `projCount_eq_ncard`,
  `projCountEmpty_eq_ncard`; executable on integer points and vectors.
* `h₅ᵖ(6) = 0` (Proposition 4), fact (i), and the bounds `2^(⌈k/2⌉-2) < ESᵖ(k)` and
  `ESᵖ(k) ≤ C(2k-4, k-2) + 1` for planar point sets.
-/
