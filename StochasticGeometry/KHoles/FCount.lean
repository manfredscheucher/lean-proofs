/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.FFun

/-!
# `F(E)` is bounded by the number of boundary crossings

The bound `F(E(p₁, p₂)) ≤ 2 (1 + #(p₁p₂ ∩ ∂K))` from the proof of part (a) of the theorem on
non-convex regions of the follow-up paper on holes in random point sets (in preparation): off
finitely many points, `E(p₁, p₂)` is a union of at most `1 + #(p₁p₂ ∩ ∂K)` intervals, each of
which contributes at most `2` (the lemma on bounds for `F`).

* `subset_or_disjoint_of_inter_frontier`: a preconnected set missing `∂E` lies in `E` or misses it.
* `Ffun_le_of_frontier_subset`: if the frontier of `E ⊆ [0, 1]` inside `(0, 1)` is contained in a
  finite set `Z`, then `F(E) ≤ 2 (#Z + 1)`.
* `Ffun_segSet_le_encard`: for closed `K`, `F(E(p₁, p₂)) ≤ 2 (#{s ∈ [0,1] : b_s ∈ ∂K} + 1)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-- A preconnected set that does not meet `frontier E` is contained in `E` or disjoint from it. -/
lemma subset_or_disjoint_of_inter_frontier {X : Type*} [TopologicalSpace X] {S E : Set X}
    (hS : IsPreconnected S) (hSE : ∀ x ∈ S, x ∉ frontier E) : S ⊆ E ∨ Disjoint S E := by
  have hsub : S ⊆ interior E ∪ (closure E)ᶜ := by
    intro x hx
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not] at h
    exact hSE x hx ⟨h.2, h.1⟩
  rcases hS.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.2 interior_subset_closure)) hsub
    with h | h
  · exact Or.inl (h.trans interior_subset)
  · exact Or.inr (Set.disjoint_left.2 fun x hx hxE => h hx (subset_closure hxE))

/-- The induction step of `Ffun_le_of_frontier_subset`: the part of `F(E)` over `(α, β)`. -/
private lemma setLIntegral_inter_Ioo_le {E : Set ℝ} (Z : Finset ℝ)
    (hZ : ∀ x ∈ Ioo (0 : ℝ) 1, x ∈ frontier E → x ∈ Z) (n : ℕ) :
    ∀ α β : ℝ, 0 ≤ α → β ≤ 1 → (Z.filter (· ∈ Ioo α β)).card = n →
      ∫⁻ x in E ∩ Ioo α β, (aE E x)⁻¹ ≤ 2 * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α β hα hβ hn
  rcases (Z.filter (· ∈ Ioo α β)).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · have hfr : ∀ x ∈ Ioo α β, x ∉ frontier E := fun x hx hxf => by
      have hxZ := hZ x ⟨hα.trans_lt hx.1, hx.2.trans_le hβ⟩ hxf
      have : x ∈ Z.filter (· ∈ Ioo α β) := Finset.mem_filter.2 ⟨hxZ, hx⟩
      rw [h0] at this
      exact Finset.notMem_empty x this
    rcases subset_or_disjoint_of_inter_frontier isPreconnected_Ioo hfr with h | h
    · rw [inter_eq_right.2 h]
      exact (setLIntegral_inv_aE_le_two ordConnected_Ioo h
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc hα hβ))).trans
          (calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one _).symm
            _ ≤ 2 * (n + 1) := by gcongr; exact le_add_self)
    · rw [inter_comm, h.inter_eq]
      simp
  · obtain ⟨hzZ, hzI⟩ := Finset.mem_filter.1 hz
    set A := Z.filter (· ∈ Ioo α z)
    set B := Z.filter (· ∈ Ioo z β)
    have hcard : A.card + B.card + 1 ≤ n := by
      have hdisj : Disjoint A B := Finset.disjoint_left.2 fun x hxA hxB =>
        lt_asymm (Finset.mem_filter.1 hxA).2.2 (Finset.mem_filter.1 hxB).2.1
      have hzAB : z ∉ A ∪ B := by simp [A, B]
      rw [← hn, ← Finset.card_union_of_disjoint hdisj, ← Finset.card_insert_of_notMem hzAB]
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, A, B] at hx ⊢
      rcases hx with rfl | ⟨hx, hx1, hx2⟩ | ⟨hx, hx1, hx2⟩
      · exact ⟨hzZ, hzI⟩
      · exact ⟨hx, hx1, hx2.trans hzI.2⟩
      · exact ⟨hx, hzI.1.trans hx1, hx2⟩
    have hA := ih A.card (by omega) α z hα (hzI.2.le.trans hβ) rfl
    have hB := ih B.card (by omega) z β (hα.trans hzI.1.le) hβ rfl
    have hsub : E ∩ Ioo α β ⊆ (E ∩ Ioo α z ∪ E ∩ Ioo z β) ∪ {z} := by
      rintro x ⟨hxE, hx1, hx2⟩
      rcases lt_trichotomy x z with h | rfl | h
      · exact Or.inl (Or.inl ⟨hxE, hx1, h⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hxE, h, hx2⟩)
    calc ∫⁻ x in E ∩ Ioo α β, (aE E x)⁻¹
        ≤ ∫⁻ x in (E ∩ Ioo α z ∪ E ∩ Ioo z β) ∪ {z}, (aE E x)⁻¹ := lintegral_mono_set hsub
      _ ≤ (∫⁻ x in E ∩ Ioo α z, (aE E x)⁻¹) + (∫⁻ x in E ∩ Ioo z β, (aE E x)⁻¹) +
            ∫⁻ x in ({z} : Set ℝ), (aE E x)⁻¹ :=
          (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)
      _ ≤ 2 * (A.card + 1) + 2 * (B.card + 1) + 0 :=
          add_le_add (add_le_add hA hB) (setLIntegral_measure_zero _ _ Real.volume_singleton).le
      _ = 2 * ((A.card + B.card + 1 : ℕ) + 1 : ℝ≥0∞) := by push_cast; ring
      _ ≤ 2 * (n + 1) := by gcongr

/-- If `E ⊆ [0, 1]` and every frontier point of `E` in `(0, 1)` lies in the finite set `Z`, then
`F(E) ≤ 2 (#Z + 1)` (`E` is, up to finitely many points, a union of at most `#Z + 1` intervals). -/
theorem Ffun_le_of_frontier_subset {E : Set ℝ} (hE : E ⊆ Icc 0 1) (Z : Finset ℝ)
    (hZ : ∀ x ∈ Ioo (0 : ℝ) 1, x ∈ frontier E → x ∈ Z) : Ffun E ≤ 2 * (Z.card + 1) := by
  have hsub : E ⊆ E ∩ Ioo 0 1 ∪ {0, 1} := by
    intro x hx
    rcases eq_or_lt_of_le (hE hx).1 with h | h
    · exact Or.inr (Or.inl h.symm)
    rcases eq_or_lt_of_le (hE hx).2 with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨hx, h, h'⟩
  have h01 : volume ({0, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  calc Ffun E ≤ ∫⁻ x in E ∩ Ioo 0 1 ∪ {0, 1}, (aE E x)⁻¹ := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in E ∩ Ioo 0 1, (aE E x)⁻¹) + ∫⁻ x in ({0, 1} : Set ℝ), (aE E x)⁻¹ :=
        lintegral_union_le _ _ _
    _ ≤ 2 * ((Z.filter (· ∈ Ioo (0 : ℝ) 1)).card + 1) + 0 := by
        gcongr
        · exact setLIntegral_inter_Ioo_le Z hZ _ 0 1 le_rfl le_rfl rfl
        · exact (setLIntegral_measure_zero _ _ h01).le
    _ ≤ 2 * (Z.card + 1) := by
        rw [add_zero]
        gcongr
        exact Finset.filter_subset _ _

/-- A point `s ∈ (0, 1)` on the frontier of `E(p₁, p₂)` gives a point `b_s` of `∂K`
(`K` closed). -/
lemma mem_frontier_of_mem_frontier_segSet {K : Set (ℝ × ℝ)} (hK : IsClosed K) (p₁ p₂ : ℝ × ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hsf : s ∈ frontier (segSet K p₁ p₂)) :
    p₁ + s • (p₂ - p₁) ∈ frontier K := by
  set b : ℝ → ℝ × ℝ := fun t => p₁ + t • (p₂ - p₁)
  have hb : Continuous b := by fun_prop
  rw [hK.frontier_eq]
  refine ⟨?_, fun hint => hsf.2 ?_⟩
  · by_contra hnK
    obtain ⟨t, htU, htS⟩ :=
      mem_closure_iff.1 hsf.1 (b ⁻¹' Kᶜ) (hK.isOpen_compl.preimage hb) hnK
    exact htU htS.2
  · refine mem_interior.2 ⟨b ⁻¹' interior K ∩ Ioo 0 1, ?_,
      isOpen_interior.preimage hb |>.inter isOpen_Ioo, hint, hs⟩
    rintro t ⟨ht, ht01⟩
    exact ⟨Ioo_subset_Icc_self ht01, interior_subset ht⟩

/-- `F(E(p₁, p₂)) ≤ 2 (#(p₁p₂ ∩ ∂K) + 1)` for closed `K` (proof of part (a) of the theorem on
non-convex regions). -/
theorem Ffun_segSet_le_encard {K : Set (ℝ × ℝ)} (hK : IsClosed K) (p₁ p₂ : ℝ × ℝ) :
    Ffun (segSet K p₁ p₂) ≤
      2 * (({s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p₁ + s • (p₂ - p₁) ∈ frontier K}.encard : ℝ≥0∞) + 1) := by
  set S := {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ p₁ + s • (p₂ - p₁) ∈ frontier K}
  rcases S.finite_or_infinite with hS | hS
  · rw [hS.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    refine Ffun_le_of_frontier_subset (fun s hs => hs.1) hS.toFinset fun x hx hxf => ?_
    exact hS.mem_toFinset.2 ⟨Ioo_subset_Icc_self hx,
      mem_frontier_of_mem_frontier_segSet hK p₁ p₂ hx hxf⟩
  · rw [hS.encard_eq, ENat.toENNReal_top, top_add, ENNReal.mul_top two_ne_zero]
    exact le_top

end KHoles
