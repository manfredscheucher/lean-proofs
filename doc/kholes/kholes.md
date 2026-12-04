# KHoles: k-holes in random point sets

Library `KHoles`, files `StochasticGeometry/KHoles/` (namespace `KHoles`), `lake build KHoles`.

## Setting

Let `K ⊆ ℝ²` have area 1, and let `n` points be chosen independently and uniformly in `K`. A
`k`-hole is a set of `k` of the points in convex position whose convex hull contains no other
point. `EH K n k` is the expected number of `k`-holes (`HoleDefs.lean`). For `k = 3` the deficit
is `Dfct K n = 4 C(n,2) − EH K n 3`, and `Eerr K n = EH K n 3 − (2n² − (2 + 8π²/3) n)`.

## What is proved

### Theorem 7 of BSV23: `EH / n² → C(k)`

* `tendsto_EH_div_sq` (`Theorem7.lean`): for convex `K` and `k ≥ 3`, `EH K n k / n² → C k`. No
  boundedness, closedness or measurability of `K` is assumed.
* The steps in between:
  * `EH_eq_choose_mul` (`Exchange.lean`): `EH = C(n,k) · P(the other n − k points miss the hull)`,
  * `DiamSqueeze.lean`, `PairLimit.lean`: squeeze by the pair of points at maximal distance, and
    the scaled limit `limInt m`,
  * `limInt_eq` (`LimitIntegral.lean`): `limInt m = m! · 2 · C(m+2)`, by splitting into upper and
    lower caps,
  * `capInt_toReal` (`CapClosedForm.lean`): the cap integral over the simplex is `a m / 2^m`.

### The constants `C(k)`

Closed forms (`Constants.lean`):

* `a m = 2^m/(m+1) · ∑_{j ≤ m/2} (−1)^j π^{2j}/(2j)! · C(2m−2j, m)` (cap numbers),
* `C k = 2^{k−2}/k · ∑_{1 ≤ j ≤ k/2} (−1)^{j+1} (2π)^{2j−2}/(2j−1)! · C(2k−2j−1, k−1)`,
* `Cconv_eq_C_all` (`Convolution.lean`): `C k = ½ ∑_m a_m a_{k−2−m}` for all `k`, with the
  generating functions `genfun_a`, `genfun_C` and explicit values `C 3, …, C 10`.

The proof uses a telescoping series and Euler's sine product (`EulerTelescope.lean`), so no
hypergeometric functions or Gauss summation are needed (Mathlib has neither). Coefficients of
powers of the Catalan series are computed by a recursion (`CatalanPower.lean`), and the
convolution identity uses `2 sin²(πα) + cos(2πα) = 1` (`Convolution.lean`).

### Empty triangles: error term `O(n^{1/2})` and the exact formula

For convex `K` of area 1 and `n ≥ 3`:

* `four_choose_two_eq` (`ExactRep.lean`): `4 C(n,2) = EH K n 3 + DL K n + DB K n` (lens term and
  boundary term).
* `error_term_three_holes` (`ErrorTerm.lean`): `2n/√3 ≤ Dfct` and
  `−140 √n ≤ Dfct − (8π²/3) n ≤ 5600 √n`; corollary `EH_three_asymp_abs`:
  `|EH K n 3 − (2n² − (2 + 8π²/3) n)| ≤ 5600 √n`.
* `thm_exact` (`ExactTheorem.lean`, compact `K`): the chord-function formula
  `EH K n 3 = 2n² − (2 + 8π²/3) n + (8/3) ∫₀¹ ω_n Ψ_K` with `Ψ_K ≥ 0` integrable and
  `∫ Ψ_K = π²` (`PsiK`, `ChordDefs.lean`); `prop_errorexplicit`:
  `(8π²/3) n − 140 √n ≤ Dfct ≤ (8π²/3) n`.

### Smooth bodies (`n^{1/3}`) and polygons (`log² n`)

* `thm_smooth_moreover` (`SmoothTheorem.lean`): for a smooth convex body,
  `Eerr K n / n^{1/3} → C_ap · ap(K)` (affine perimeter `affPerim`, constant `Cap`);
  `thm_smooth`: `c n^{1/3} ≤ Eerr K n ≤ C n^{1/3}` for large `n`.
* `thm_poly_moreover` (`PolyTheorem.lean`): for a convex polygon with `r` vertices,
  `|Eerr K n − 4r log² n| ≤ C log n`; `thm_poly`: `c log² n ≤ Eerr K n ≤ C log² n` for large `n`.

### Cancellation of the perimeter terms

The lens term and the boundary term each contain a term `3√(2π) c₂ per(K) √n`, with opposite
signs (`CancelTheorem.lean`):

* `rem_cancel_DL`: `DL K n = (8π²/3) n − 3√(2π) c₂ per(K) √n + O(log n)` for compact convex `K`,
* `rem_cancel_DB_smooth`: `DB K n = 3√(2π) c₂ per(K) √n − C_ap ap(K) n^{1/3} + o(n^{1/3})` for
  smooth bodies, `rem_cancel_DB_poly`: `DB K n = 3√(2π) c₂ per(K) √n − 4r log² n + O(log n)` for
  polygons.

`per(K)` is the Euclidean 1-dimensional Hausdorff measure of `∂K` (`perim`, `CancelDefs.lean`).
Cauchy's formula is proved, not assumed: `Convex.hausdorffMeasure_frontier_eq_integral_supportFunction`
(`MathlibCandidates/CauchyFormula.lean`) and `integral_Ilen_eq_two_perim` (`PerimCauchy.lean`).

### Non-convex regions

`c(K) = E[F(E(p₁,p₂))]` (`cK`, `NcDefs.lean`), where `E(p₁,p₂)` is the part of the segment
`p₁p₂` in `K`, as a subset of `[0,1]`.

* (a) `thm_annulus_a` (`TheoremAFinite.lean`): for compact `K` of area 1 whose boundary lies in
  finitely many curves of bounded variation, `c(K) < ∞` and `c(K) ≤ liminf EH K n 3 / n²`.
* (b) `tendsto_EH_three_diff_ball` (`TheoremB.lean`): for a convex body minus an open disk,
  `EH K n 3 / n² → c(K)` and `c(K) ≤ 4`; `tendsto_EH_three_diff_iUnion_ball`
  (`TheoremBMulti.lean`): the same for several disks with disjoint closures, with `c(K) < ∞`.
* (c) annulus: `cK_annulus_eq` (`AnnulusBasic.lean`): `c` depends only on `σ = r/R`;
  `tendsto_cAnn_zero`, `tendsto_cAnn_one` (`AnnulusLimit.lean`): `c → 2` as `σ → 0` and
  `c → 4 ln 2` as `σ → 1`.

### k-holes near a hole

* `exists_EH_ge_khole` (`KHole.lean`): if `K = C \ U` with `C` a convex body and `U` an open disk
  whose boundary meets the interior of `C`, then `EH K n k ≥ c n^{k/2}` for `n ≥ k` (`k ≥ 3`).
* `exists_EH_ge_khole_multi` (`KHoleMulti.lean`): the same for several disks with disjoint
  closures, one of which meets the interior of `C`.

## Formalisation choices

* Smooth convex bodies are given by a `C²`, `2π`-periodic support function `f` with radius of
  curvature `f + f'' > 0` (`SmoothSupport`, `bodyOf`); `ap(K) = ∫₀^{2π} (f + f'')^{2/3}`. The
  equivalence with a `C²` boundary of positive curvature is not formalised.
* Convex polygons are given by their outer normal angles and support values (`IsPolygon`,
  `polyOf`). The equivalence with the convex hull of `r` points in convex position is not
  formalised.
* `∫ Ψ_K = π²` is proved by limits (Fatou and dominated convergence, using the error term
  `O(n^{1/2})`) instead of by Fourier analysis.
* The boundary term `DB` is stated for the closed set `K` itself, not for its interior.
* Part (a) for non-convex regions is also proved under the weaker hypothesis
  `volume (frontier K) = 0` (`le_liminf_EH_three`, `TheoremA.lean`).
* Theorem 7 is proved with one dominated convergence per pair of points and the single bound
  `e^{−B/2}`, which is integrable because of the closed form, instead of the estimates over pairs
  in BSV23.
* Quantities that can be infinite (`EH`, `c(K)`, `F`) take values in `ℝ≥0∞`. Distances are
  Euclidean via `sqDist 1`, since the norm on `ℝ × ℝ` in Mathlib is the sup norm.

`MathlibCandidates/` contains general results in Mathlib style, intended for upstreaming:
Cauchy's formula, the Hausdorff measure of curves, the boundary curve of a planar convex body,
Lipschitz reparametrisation of curves of bounded variation.

## Axioms

None beyond `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## Sources

* M. Balko, M. Scheucher, P. Valtr, *Holes and islands in random point sets*,
  https://arxiv.org/abs/2003.00909 (BSV22).
* M. Balko, M. Scheucher, P. Valtr, *Tight bounds on the expected number of holes in random point
  sets*, https://arxiv.org/abs/2111.12533 (BSV23), Theorem 7.
* Everything else (closed form of `C(k)`, error term, smooth bodies, polygons, cancellation of the
  perimeter terms, non-convex regions, k-holes near a hole): the follow-up paper on holes in
  random point sets (in preparation).
