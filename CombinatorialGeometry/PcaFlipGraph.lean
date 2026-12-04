/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
/-
Triangle flip connectivity of intersecting arrangements of pseudocircles (FROS Theorems 3 and 4,
Lemma 2), and of pseudoline arrangements in the signotope model (FROS Theorem 1, `n ≤ 7` and
`n ≥ 24`, with the literature axiom `fz_balinski` in `Pca/FlipGraph/PL/Axioms.lean` and the
catalog axiom `OrientedMatroids.finschi_rank3_complete` behind `stretchable_le_seven`;
Felsner–Kriegel is proved in `Pca/FlipGraph/PL/FK/`). See
`doc/pca/flipgraph.md`.
-/
import Pca.FlipGraph.Final
import Pca.FlipGraph.PL.Large

/-!
# Source

Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.
-/
