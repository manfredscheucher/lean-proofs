/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ConvexCount.Main

/-!
# Counting convex polygons in planar point sets

Formalization of the dynamic program of J. S. B. Mitchell, G. Rote, G. Sundaram, G. Woeginger,
*Counting convex polygons in planar point sets*, Inf. Process. Lett. 56 (1995) 191–194, which
counts the convex `k`-gons (recursion (3)) and the empty convex `k`-gons (Section 4) of a planar
point set.

* `ConvexCount.Algorithm`: the algorithm over an orientation oracle, and its tabulated version.
* `ConvexCount.Chains`: what the recursion counts (lists of vertices).
* `ConvexCount.Geometry`, `ConvexCount.Fans`: these lists are the convex polygons
  (`ConvexCount.count_eq_card`).
* `ConvexCount.Holes`: empty polygons are the `k`-holes of `KHoles.IsHole`
  (`ConvexCount.countEmpty_eq_holeCount`).
* `ConvexCount.Incremental`: the incremental evaluation of recursion (2) (sorting around `q`
  and one sweep per column).
* `ConvexCount.Main`: executable versions for integer points, examples.
-/
