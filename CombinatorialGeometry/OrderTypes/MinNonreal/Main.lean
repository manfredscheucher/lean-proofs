/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.MinNonreal.Realize
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# An infinite family of minimal non-realizable rank-3 chirotopes

J. Bokowski, B. Sturmfels, *An infinite family of minor-minimal nonrealizable 3-chirotopes*,
Math. Z. 200 (1989) 583–589, Lemma 1 (p. 586) and Theorem 1 (p. 587) for rank 3.

For every odd `l ≥ 5` the chirotope `χ_l = bsChirotope l` on `2 l` elements
* is a uniform rank-3 chirotope (`IsChirotope3`, non-zero on distinct triples),
* is not realizable by points in the plane,
* has all proper restrictions (minors by deletion) realizable.

The realizations: `exists_realization` (file `Realize`) with window start `c + 1` for the
deletion of the vertex `V_c` and `c + 2` for the far point `F_c`, assembled from the signs for
`ε → 0⁺` and then `R → ∞`.

Main results: `bsChirotope_minimal`, `infinite_minimal_nonrealizable`.
Deviation from the paper (decisions MN-D1, MN-D2 in `_private/doc/ordertypes-minimal.md`): the
paper's `χ_l` is completed where the paper leaves it undefined, and only odd `l` are covered.
-/

namespace OrderTypes.MinNonreal

open Filter Topology

variable {l : ℕ} [NeZero l]

/-- The bent configuration: vertices `X w ε a`, far points `R U ε i`. -/
noncomputable def Pt (w : ℤ) (ε R : ℝ) : El l → ℝ × ℝ
  | .inl a => X w ε a
  | .inr i => R • U ε i

/-- The triples that `Pt w` realizes correctly: all but `{V_{w-1}, V_w, F_{w-2}}`. -/
def Good (w : ℤ) : El l → El l → El l → Prop
  | .inl a, .inl b, .inr i => WinOK l w a b i
  | .inl a, .inr i, .inl b => WinOK l w a b i
  | .inr i, .inl a, .inl b => WinOK l w a b i
  | _, _, _ => True

/-! ### Repeated elements -/

omit [NeZero l] in
theorem sgnS_zero : sgnS l 0 = 0 := sgnS_of_dvd (dvd_zero _)

theorem chiS_eq_zero_of_eq {x y z : El l} (h : x = y ∨ x = z ∨ y = z) :
    chiS x y z = 0 := by
  rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_or, or_false] at h <;>
    rcases h with rfl | rfl | rfl <;> simp [chiS, vvv, vvf, vff, sub_self, sgnS_zero]

theorem orient_eq_zero_of_eq {p q r : ℝ × ℝ} (h : p = q ∨ p = r ∨ q = r) : orient p q r = 0 := by
  rcases h with rfl | rfl | rfl
  · exact orient_self12 _ _
  · rw [← orient_rotate, ← orient_rotate, orient_self12]
  · rw [← orient_rotate, orient_self12]

/-! ### The realization -/

theorem exists_realization (hodd : Odd l) (hl5 : 5 ≤ l) (w : ℤ) :
    ∃ P : El l → ℝ × ℝ, ∀ x y z, Good w x y z → orient (P x) (P y) (P z) = chiS x y z := by
  have hl : 0 < l := by omega
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ a b c : Fin l, a ≠ b → a ≠ c → b ≠ c →
        SignType.sign (det3 (X w ε a) (X w ε b) (X w ε c)) = vvv a b c) ∧
      (∀ a b c : Fin l, a ≠ b → a ≠ c → b ≠ c →
        SignType.sign (det3 (U ε a) (U ε b) (U ε c)) = vvv a b c) ∧
      (∀ a b : Fin l, a ≠ b → SignType.sign (cr (U ε a) (U ε b)) = vff a b) ∧
      (∀ a b i : Fin l, a ≠ b → WinOK l w a b i →
        SignType.sign (cr (X w ε b - X w ε a) (U ε i)) = vvf a b i) := by
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_))
    · exact eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c =>
        eventually_imp_distrib_left.2 fun hab => eventually_imp_distrib_left.2 fun hac =>
          eventually_imp_distrib_left.2 fun hbc => ev_vvv hl w hab hac hbc
    · exact eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c =>
        eventually_imp_distrib_left.2 fun hab => eventually_imp_distrib_left.2 fun hac =>
          eventually_imp_distrib_left.2 fun hbc => ev_fff hl hab hac hbc
    · exact eventually_all.2 fun a => eventually_all.2 fun b =>
        eventually_imp_distrib_left.2 fun hab => ev_vff hodd hab
    · exact eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun i =>
        eventually_imp_distrib_left.2 fun hab => eventually_imp_distrib_left.2 fun hok =>
          ev_vvf hodd hl5 w hab hok
  obtain ⟨ε, h1, h2, h3, h4⟩ := hε.exists
  have nz : ∀ {x : ℝ} {s : SignType}, SignType.sign x = s → s ≠ 0 → x ≠ 0 :=
    fun hx hs h0 => hs (by rw [← hx, h0, sign_zero])
  have hR : ∀ᶠ R in atTop, ∀ x y z : El l, Good w x y z →
      orient (Pt w ε R x) (Pt w ε R y) (Pt w ε R z) = chiS x y z := by
    refine eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun z => ?_
    by_cases hd : x = y ∨ x = z ∨ y = z
    · refine Eventually.of_forall fun R _ => ?_
      rw [chiS_eq_zero_of_eq hd]
      apply orient_eq_zero_of_eq
      rcases hd with rfl | rfl | rfl <;> simp
    · push Not at hd
      obtain ⟨hxy, hxz, hyz⟩ := hd
      rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
        simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq] at hxy hxz hyz
      · exact Eventually.of_forall fun R _ => by
          simp only [Pt, orient, chiS]; exact h1 a b c hxy hxz hyz
      · refine eventually_imp_distrib_left.2 fun hg => ?_
        have hv := h4 a b c hxy hg
        filter_upwards [orient_far_vvf (X w ε a) (X w ε b) (U ε c)
          (nz hv (vvf_ne_zero c hxy))] with R hR
        simp only [Pt, chiS]; rw [hR, hv]
      · refine eventually_imp_distrib_left.2 fun hg => ?_
        have hv := h4 a c b hxz hg
        filter_upwards [orient_far_vvf (X w ε a) (X w ε c) (U ε b)
          (nz hv (vvf_ne_zero b hxz))] with R hR
        simp only [Pt, chiS]; rw [orient_swap23, hR, hv]
      · have hv := h3 b c hyz
        filter_upwards [orient_far_vff (X w ε a) (U ε b) (U ε c)
          (nz hv (vff_ne_zero hodd hyz))] with R hR _
        simp only [Pt, chiS]; rw [hR, hv]
      · refine eventually_imp_distrib_left.2 fun hg => ?_
        have hv := h4 b c a hyz hg
        filter_upwards [orient_far_vvf (X w ε b) (X w ε c) (U ε a)
          (nz hv (vvf_ne_zero a hyz))] with R hR
        simp only [Pt, chiS]; rw [← orient_rotate, hR, hv]
      · have hv := h3 a c hxz
        filter_upwards [orient_far_vff (X w ε b) (U ε a) (U ε c)
          (nz hv (vff_ne_zero hodd hxz))] with R hR _
        simp only [Pt, chiS]; rw [orient_swap12, hR, hv]
      · have hv := h3 a b hxy
        filter_upwards [orient_far_vff (X w ε c) (U ε a) (U ε b)
          (nz hv (vff_ne_zero hodd hxy))] with R hR _
        simp only [Pt, chiS]; rw [orient_rotate, hR, hv]
      · filter_upwards [orient_far_fff (U ε a) (U ε b) (U ε c)] with R hR _
        simp only [Pt, chiS]; rw [hR]; exact h2 a b c hxy hxz hyz
  obtain ⟨R, hR⟩ := hR.exists
  exact ⟨Pt w ε R, hR⟩

/-! ### The deletions -/

theorem good_V (hl5 : 5 ≤ l) (c : Fin l) {x y z : El l} (hx : x ≠ .inl c) (hy : y ≠ .inl c)
    (hz : z ≠ .inl c) : Good (zz c + 1) x y z := by
  rcases x with a | a <;> rcases y with b | b <;> rcases z with d | d <;>
    simp only [Good, ne_eq, Sum.inl.injEq] at hx hy hz ⊢ <;> try trivial
  all_goals first
    | exact winOK_V hl5 c hx hy
    | exact winOK_V hl5 c hx hz
    | exact winOK_V hl5 c hy hz

theorem good_F (hl5 : 5 ≤ l) (c : Fin l) {x y z : El l} (hx : x ≠ .inr c) (hy : y ≠ .inr c)
    (hz : z ≠ .inr c) : Good (zz c + 2) x y z := by
  rcases x with a | a <;> rcases y with b | b <;> rcases z with d | d <;>
    simp only [Good, ne_eq, Sum.inr.injEq] at hx hy hz ⊢ <;> try trivial
  all_goals first
    | exact winOK_F hl5 c hz
    | exact winOK_F hl5 c hy
    | exact winOK_F hl5 c hx

/-- Every one-element deletion of `χ_l` is realizable. -/
theorem realizes_deletion (hodd : Odd l) (hl5 : 5 ≤ l) (k : El l) :
    ∃ P : El l → ℝ × ℝ, ∀ x y z, x ≠ k → y ≠ k → z ≠ k →
      orient (P x) (P y) (P z) = chiS x y z := by
  rcases k with c | c
  · obtain ⟨P, hP⟩ := exists_realization hodd hl5 (zz c + 1)
    exact ⟨P, fun x y z hx hy hz => hP x y z (good_V hl5 c hx hy hz)⟩
  · obtain ⟨P, hP⟩ := exists_realization hodd hl5 (zz c + 2)
    exact ⟨P, fun x y z hx hy hz => hP x y z (good_F hl5 c hx hy hz)⟩

theorem bsChirotope_deletions (hodd : Odd l) (hl5 : 5 ≤ l) (k : Fin (2 * l)) :
    ∃ P, RealizesExcept P (bsChirotope l) k := by
  obtain ⟨Q, hQ⟩ := realizes_deletion hodd hl5 (labeling l k)
  refine ⟨Q ∘ labeling l, fun a b c ha hb hc => ?_⟩
  have inj := (labeling l).injective
  exact hQ _ _ _ (fun h => ha (inj h)) (fun h => hb (inj h)) (fun h => hc (inj h))

/-- **Minimal non-realizable chirotopes** (Bokowski–Sturmfels 1989, Lemma 1, p. 586, for odd
`l`): for odd `l ≥ 5`, `χ_l` is a uniform rank-3 chirotope on `2 l` elements that is not
realizable by points in the plane, while every proper restriction is realizable. -/
theorem bsChirotope_minimal (hodd : Odd l) (hl5 : 5 ≤ l) :
    IsChirotope3 (bsChirotope l) ∧
      (∀ a b c, a ≠ b → a ≠ c → b ≠ c → bsChirotope l a b c ≠ 0) ∧
      ¬Realizable (bsChirotope l) ∧
      ∀ (m : ℕ) (f : Fin m → Fin (2 * l)), Function.Injective f → m < 2 * l →
        Realizable ((bsChirotope l).restrict f) := by
  refine ⟨isChirotope3_of_deletions (by omega) _ (bsChirotope_deletions hodd hl5),
    fun a b c hab hac hbc => ?_, not_realizable_bsChirotope hl5,
    fun m f hf hm => realizable_restrict_of_deletions _ (bsChirotope_deletions hodd hl5) f hf hm⟩
  have inj := (labeling l).injective
  exact chiS_ne_zero hodd (fun h => hab (inj h)) (fun h => hac (inj h)) (fun h => hbc (inj h))

/-- A rank-3 chirotope on `n` elements that is uniform, not realizable, and minimal (every
proper restriction realizable). -/
def MinimalNonrealizable (n : ℕ) : Prop :=
  ∃ χ : Chirotope n, IsChirotope3 χ ∧ (∀ a b c, a ≠ b → a ≠ c → b ≠ c → χ a b c ≠ 0) ∧
    ¬Realizable χ ∧ ∀ (m : ℕ) (f : Fin m → Fin n), Function.Injective f → m < n →
      Realizable (χ.restrict f)

omit [NeZero l] in
theorem minimalNonrealizable_two_mul (hodd : Odd l) (hl5 : 5 ≤ l) :
    MinimalNonrealizable (2 * l) := by
  have : NeZero l := ⟨by omega⟩
  exact ⟨bsChirotope l, bsChirotope_minimal hodd hl5⟩

/-- **There are infinitely many `n` with a minimal non-realizable uniform rank-3 chirotope on
`n` elements**, namely all `n = 2 l`, `l ≥ 5` odd (Bokowski–Sturmfels 1989, Theorem 1 for rank
`3`, p. 587). -/
theorem infinite_minimal_nonrealizable : {n : ℕ | MinimalNonrealizable n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  exact ⟨2 * (2 * N + 5), minimalNonrealizable_two_mul ⟨N + 2, by ring⟩ (by omega), by omega⟩

end OrderTypes.MinNonreal
