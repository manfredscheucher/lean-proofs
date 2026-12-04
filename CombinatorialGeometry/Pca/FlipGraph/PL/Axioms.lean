/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Literature results used for FROS Theorem 1

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

The three results that FROS cite without proof for Theorem 1, in the form FROS use them.
* `fz_balinski`: taken as an axiom (TODO: prove).
* `stretchable_le_seven`: proved from `OrientedMatroids.realizable_rank3_of_simple` (which uses the
  catalog axiom `OrientedMatroids.finschi_rank3_complete`) via the translation signotope ↦
  chirotope ↦ lines (`Translate/SigChirotope.lean`, `Translate/SigLines.lean`).
* Felsner–Kriegel (at least `n - 2` triangles): proved, `Pca.FlipGraph.PL.felsner_kriegel` in
  `Pca/FlipGraph/PL/FK/Main.lean`.
-/
import Pca.FlipGraph.PL.Defs
import Translate.SigLines
import OrientedMatroids.SmallRank3

namespace Pca.FlipGraph.PL

/-- **Felsner–Ziegler and Balinski** (FROS Corollary 11): for every slope vector
`λ₁ < … < λₙ` the flip graph `F_Λ` on the arrangements realizable by lines with these slopes is
`(n-2)`-connected.

FROS Theorem 10: S. Felsner, G. M. Ziegler, *Zonotopes associated with higher Bruhat orders*,
Discrete Mathematics 241 (2001), 301–312: `F_Λ` is the skeleton graph of an `(n-2)`-dimensional
zonotope. With M. L. Balinski, *On the graph structure of convex polyhedra in `n`-space*, Pacific
Journal of Mathematics 11 (1961), 431–434 (the skeleton graph of a `d`-polytope is
`d`-connected) this gives FROS Corollary 11.

Here `F_Λ` is the subgraph of `flipGraph n` induced by `lineSigs s` (lines `y = s i * x + t i`).
Taken as an axiom. TODO: prove. -/
axiom fz_balinski {n : ℕ} (s : Fin n → ℝ) (hs : StrictMono s) :
    IsKConnected ((flipGraph n).induce (lineSigs s)) (n - 2)

/-- **Goodman–Pollack** (FROS [28], section 3.2.1): every projective arrangement of at most `8`
pseudolines is stretchable. FROS: "By adding a line at infinity, we can embed an Euclidean
arrangement into a projective arrangement. [...] all Euclidean arrangement with `n ≤ 7`
pseudolines can be realized." In the signotope model: every 3-signotope on `n ≤ 7` elements is
realized by lines (`Realizes`, the marked cell on top).

J. E. Goodman, R. Pollack, *Proof of Grünbaum's conjecture on the stretchability of certain
arrangements of pseudolines*, Journal of Combinatorial Theory, Series A 29 (1980).

Proof: the signotope with the line at infinity added is a simple rank-3 chirotope on `n + 1 ≤ 8`
elements (`Translate.isChirotope_sigChi`, `Translate.simple_sigChi`), hence realizable by vectors
(`OrientedMatroids.realizable_rank3_of_simple`), and the vectors give lines
(`Translate.exists_realizes_of_realizable`). For `n < 2` there is nothing to realize. -/
theorem stretchable_le_seven {n : ℕ} (hn : n ≤ 7) (σ : Sigs n) :
    ∃ s t : Fin n → ℝ, Realizes s t σ.1 := by
  rcases lt_or_ge n 2 with h | h
  · refine ⟨fun i => (i : ℕ), fun _ => 0, fun a b hab => by simpa using hab, ?_⟩
    intro a b c hab hbc
    have := c.2
    have : a.val < b.val := hab
    have : b.val < c.val := hbc
    omega
  · exact Translate.exists_realizes_of_realizable h σ.1
      (OrientedMatroids.realizable_rank3_of_simple (by omega)
        (Translate.isChirotope_sigChi (by omega) (Translate.isSig_extendTop σ.2.1))
        (Translate.simple_sigChi (by omega) _))

end Pca.FlipGraph.PL
