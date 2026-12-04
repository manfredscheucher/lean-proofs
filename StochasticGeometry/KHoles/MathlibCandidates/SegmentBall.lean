/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Small helper lemmas for counting segment crossings

## Main results

* `Real.volume_closedBall_prod`: in `ℝ × ℝ` (sup metric) a closed ball of radius `r` has volume
  `(2r)²`.
* `Set.toENNReal_encard_le_of_forall_finset`: to bound `s.encard` (as an `ℝ≥0∞`) it suffices to
  bound the cardinalities of the finite subsets of `s`.
* `Nat.eventually_floor_mul_ne`: for distinct `t, t' ≥ 0`, eventually `⌊t M⌋₊ ≠ ⌊t' M⌋₊`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

/-- A closed ball in `ℝ × ℝ` (sup metric) of radius `r` has volume `(2r)²`. -/
theorem Real.volume_closedBall_prod (c : ℝ × ℝ) (r : ℝ) :
    volume (closedBall c r) = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
  rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_closedBall, Real.volume_closedBall]

/-- If every finite subset of `s` has at most `x` elements, then `s.encard ≤ x`. -/
theorem Set.toENNReal_encard_le_of_forall_finset {α : Type*} {s : Set α} {x : ℝ≥0∞}
    (h : ∀ F : Finset α, ↑F ⊆ s → (F.card : ℝ≥0∞) ≤ x) : (s.encard : ℝ≥0∞) ≤ x := by
  rcases s.finite_or_infinite with hs | hs
  · rw [hs.encard_eq_coe_toFinset_card]
    simpa using h hs.toFinset (by simp)
  · rw [hs.encard_eq, ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt r
    obtain ⟨F, hF, hcard⟩ := hs.exists_subset_card_eq n
    refine le_trans ?_ (h F hF)
    rw [hcard]
    exact_mod_cast hn.le

/-- For distinct `t, t' ≥ 0`, the floors `⌊t M⌋₊` and `⌊t' M⌋₊` eventually differ. -/
theorem Nat.eventually_floor_mul_ne {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hne : t ≠ t') :
    ∀ᶠ M : ℕ in atTop, ⌊t * M⌋₊ ≠ ⌊t' * M⌋₊ := by
  wlog hlt : t < t' generalizing t t'
  · exact (this ht' ht hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)).mono
      fun M h => Ne.symm h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t' - t))
  filter_upwards [eventually_ge_atTop N] with M hM
  have hM' : 1 < (t' - t) * M := by
    have : 1 / (t' - t) < M := hN.trans_le (by exact_mod_cast hM)
    rwa [div_lt_iff₀ (sub_pos.2 hlt), mul_comm] at this
  intro h
  have h1 := Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg M))
  have h2 := Nat.lt_floor_add_one (t' * M)
  rw [h] at h1
  nlinarith
