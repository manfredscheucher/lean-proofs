/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.TheoremA
import KHoles.FCount
import KHoles.SegmentCrossing
import KHoles.MathlibCandidates.BoundedVariationLipschitz
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Non-convex regions: `c(K) < ∞` for boundaries in finitely many rectifiable curves

The first sentence of the theorem on non-convex regions in the follow-up paper on holes in random
point sets (in preparation), and the combination with part (a):

* `cK_lt_top_of_lipschitz`: if `frontier K` is covered by finitely many Lipschitz images of
  `[0, 1]`, then `c(K) < ∞`;
* `cK_lt_top_of_rectifiable`: the same for finitely many curves `γ i` of bounded variation on
  `[0, 1]` (rectifiable curves; continuity is not needed);
* `thm_annulus_a`: under the paper's hypothesis, `c(K) < ∞` and `c(K) ≤ liminf EH₃(n) / n²`.

Proof of `c(K) < ∞` (as in the paper, with an elementary count instead of Crofton's formula):
`F(E(p₁, p₂)) ≤ 2 (1 + #(segment ∩ ∂K))` (`Ffun_segSet_le_encard`, from the bound `F(E) ≤ 2ν`),
the crossings with `∂K` are at most the crossings with the curves, and the expected number of
crossings of the random segment with one Lipschitz curve is finite
(`exists_measurable_encard_segment_lipschitz_le`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace KHoles

/-- **`c(K) < ∞`** if `frontier K` lies in finitely many Lipschitz curves. -/
theorem cK_lt_top_of_lipschitz {K : Set (ℝ × ℝ)} (hKc : IsCompact K) {ι : Type*} [Fintype ι]
    (γ : ι → ℝ → ℝ × ℝ) (L : ι → ℝ≥0) (hγ : ∀ i, LipschitzOnWith (L i) (γ i) (Icc 0 1))
    (hfr : frontier K ⊆ ⋃ i, γ i '' Icc 0 1) : cK K < ⊤ := by
  choose g hgm hgle hgint using fun i =>
    exists_measurable_encard_segment_lipschitz_le hKc.isBounded (hγ i)
  have hle : ∀ᵐ p ∂pairLaw K, Ffun (segSet K p.1 p.2) ≤ 2 * (∑ i, g i p + 1) := by
    have hall : ∀ᵐ p ∂pairLaw K, ∀ i, _ := ae_all_iff.2 hgle
    filter_upwards [hall] with p hp
    refine (Ffun_segSet_le_encard hKc.isClosed p.1 p.2).trans ?_
    gcongr
    calc (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ frontier K}.encard : ℕ∞) :
          ℝ≥0∞)
        ≤ ((∑ i, {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ i '' Icc 0 1}.encard :
            ℕ∞) : ℝ≥0∞) := by
          rw [ENat.toENNReal_le]
          refine le_trans (Set.encard_le_encard fun s hs => ?_) (encard_iUnion_le_of_fintype _)
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hfr hs.2)
          exact mem_iUnion.2 ⟨i, hs.1, hi⟩
      _ = ∑ i, (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p.1 + s • (p.2 - p.1) ∈ γ i '' Icc 0 1}.encard :
            ℕ∞) : ℝ≥0∞) := map_sum ENat.toENNRealRingHom _ _
      _ ≤ ∑ i, g i p := Finset.sum_le_sum fun i _ => hp i
  have hK : volume K < ⊤ := hKc.measure_lt_top
  calc cK K ≤ ∫⁻ p, 2 * (∑ i, g i p + 1) ∂pairLaw K := lintegral_mono_ae hle
    _ = 2 * (∑ i, ∫⁻ p, g i p ∂pairLaw K + pairLaw K univ) := by
        rw [lintegral_const_mul _ ((Finset.measurable_sum _ fun i _ => hgm i).add_const 1),
          lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun i _ => hgm i,
          lintegral_one]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · exact ENNReal.sum_lt_top.2 fun i _ => hgint i
        · rw [pairLaw_def, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
          exact ENNReal.mul_lt_top hK hK

/-- **`c(K) < ∞`** if `frontier K` lies in finitely many rectifiable curves, i.e. maps
`γ i : ℝ → ℝ × ℝ` of bounded variation on `[0, 1]` (the theorem on non-convex regions, first
sentence). -/
theorem cK_lt_top_of_rectifiable {K : Set (ℝ × ℝ)} (hKc : IsCompact K) {ι : Type*} [Fintype ι]
    (γ : ι → ℝ → ℝ × ℝ) (hγ : ∀ i, BoundedVariationOn (γ i) (Icc 0 1))
    (hfr : frontier K ⊆ ⋃ i, γ i '' Icc 0 1) : cK K < ⊤ := by
  choose g L hgL hsub using fun i => (hγ i).exists_lipschitzOnWith_image_superset
  exact cK_lt_top_of_lipschitz hKc g L hgL
    (hfr.trans (iUnion_mono fun i => hsub i))

/-- Part (a) of the theorem on non-convex regions under the hypothesis of the paper: the lower bound
for finitely many rectifiable boundary curves. -/
theorem le_liminf_EH_three_of_rectifiable {K : Set (ℝ × ℝ)} (hKc : IsCompact K)
    (hK1 : volume K = 1) {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℝ × ℝ)
    (hγ : ∀ i, BoundedVariationOn (γ i) (Icc 0 1)) (hfr : frontier K ⊆ ⋃ i, γ i '' Icc 0 1) :
    cK K ≤ liminf (fun n : ℕ => EH K n 3 / (n : ℝ≥0∞) ^ 2) atTop := by
  choose g L hgL hsub using fun i => (hγ i).exists_lipschitzOnWith_image_superset
  exact le_liminf_EH_three_of_lipschitz hKc hK1 g L hgL
    (hfr.trans (iUnion_mono fun i => hsub i))

/-- **The theorem on non-convex regions, first sentence and (a)**: for a compact `K` of unit area
whose frontier lies in finitely many rectifiable curves, `c(K) < ∞` and `c(K) ≤ liminf n⁻² EH₃(n)`.
-/
theorem thm_annulus_a {K : Set (ℝ × ℝ)} (hKc : IsCompact K) (hK1 : volume K = 1) {ι : Type*}
    [Fintype ι] (γ : ι → ℝ → ℝ × ℝ) (hγ : ∀ i, BoundedVariationOn (γ i) (Icc 0 1))
    (hfr : frontier K ⊆ ⋃ i, γ i '' Icc 0 1) :
    cK K < ⊤ ∧ cK K ≤ liminf (fun n : ℕ => EH K n 3 / (n : ℝ≥0∞) ^ 2) atTop :=
  ⟨cK_lt_top_of_rectifiable hKc γ hγ hfr, le_liminf_EH_three_of_rectifiable hKc hK1 γ hγ hfr⟩

end KHoles
