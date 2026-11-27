/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Literature results used for FROS Theorem 1 (axioms)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

The three results that FROS cite without proof for Theorem 1, taken as axioms in the form FROS use
them. All are on the TODO list to be proved.
-/
import Pca.FlipGraph.PL.Defs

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

Taken as an axiom. TODO: prove. -/
axiom stretchable_le_seven {n : ℕ} (hn : n ≤ 7) (σ : Sigs n) : ∃ s t : Fin n → ℝ, Realizes s t σ.1

/-- **Felsner–Kriegel**: every simple Euclidean arrangement of `n` pseudolines has at least `n - 2`
triangles. FROS section 1: "The degree of a 3-signotope in the flip graph equals the number of
triangles in the corresponding arrangement. As already noted, this number is at least `n − 2`"
(citing [FeKri99]); used in the proof of Theorem 1 for the `n - 2` triangles `t₁, …, t_{n-2}`.
In the signotope model triangles are fliples (`Pca.Great.Sig.IsFliple`). For `n ≤ 2` the bound
is trivial.

S. Felsner, K. Kriegel, *Triangles in Euclidean arrangements*, Discrete & Computational Geometry
22 (1999), 429–438.

Taken as an axiom. TODO: prove. -/
axiom felsner_kriegel {n : ℕ} (σ : Finset (Fin n) → Bool) (hσ : Pca.Great.Sig.IsSig σ) :
    ∃ F : Finset (Finset (Fin n)), n - 2 ≤ F.card ∧ ∀ T ∈ F, Pca.Great.Sig.IsFliple σ T

end Pca.FlipGraph.PL
