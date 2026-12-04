/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Pca.Great.SigDefs
import Translate.Fin5Check
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# 3-signotopes are uniform rank-3 chirotopes

Translation from the signotope model (`Pca.Great.Sig.IsSig`, a sign `τ X : Bool` on the 3-subsets
`X` of `Fin m`) to chirotopes of rank 3 (`OrientedMatroids.IsChirotope`): the alternating
extension
`sigChi τ (x, y, z) = ori(x,y) · ori(x,z) · ori(y,z) · (τ {x,y,z} ? + : -)`
(`ori(x,y)` is `+`, `-`, `0` for `x < y`, `x > y`, `x = y`, so the product of the three is the
sign of the permutation sorting `(x, y, z)`) is a simple uniform chirotope for `m ≥ 3`.

The Grassmann–Plücker relations involve at most 5 elements. Degenerate tuples follow from the
alternation; 5 distinct elements are pulled back along an order embedding `Fin 5 ↪o Fin m` to a
signotope on `Fin 5`, where all cases are checked by `decide +kernel`.

Also `extendTop σ`: the signotope on `Fin (n + 1)` adding the element `n` with sign `+` on all
triples containing it (the line at infinity of a Euclidean arrangement; then
`sigChi (extendTop σ)` is the chirotope of the projective arrangement).

Main definitions (new core definitions): `ori`, `bsign` (in `Fin5Check`), `sgn3`, `sigChi`,
`extendTop`.
Main results: `isChirotope_sigChi`, `simple_sigChi`, `isSig_extendTop`.
-/

namespace Translate

open Finset Function OrientedMatroids Pca.Great.Sig

variable {m : ℕ}

/-! ### The sign map of a signotope -/

/-- The orientation of a pair: `+` if `x < y`, `-` if `y < x`, `0` if `x = y`. -/
def ori (x y : Fin m) : SignType := if x < y then 1 else if y < x then -1 else 0

/-- The alternating extension of `τ`: the sign of the permutation sorting `(x, y, z)` times the
sign `τ {x, y, z}`, and `0` if two entries are equal. -/
def sgn3 (τ : Finset (Fin m) → Bool) (x y z : Fin m) : SignType :=
  ori x y * ori x z * ori y z * bsign (τ {x, y, z})

/-- The rank-3 sign map of a 3-signotope `τ` on `Fin m`. -/
def sigChi (τ : Finset (Fin m) → Bool) : SignMap 3 m := fun a => sgn3 τ (a 0) (a 1) (a 2)

theorem ori_swap (x y : Fin m) : ori y x = -ori x y := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [ori, h, h.not_gt]
  · simp [ori]
  · simp [ori, h, h.not_gt]

theorem ori_self (x : Fin m) : ori x x = 0 := by simp [ori]

theorem ori_ne_zero {x y : Fin m} (h : x ≠ y) : ori x y ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h <;> simp [ori, h, h.not_gt]

theorem ori_of_lt {x y : Fin m} (h : x < y) : ori x y = 1 := by simp [ori, h]

theorem bsign_ne_zero (b : Bool) : bsign b ≠ 0 := by cases b <;> simp [bsign]

theorem sgn3_swap12 (τ : Finset (Fin m) → Bool) (x y z : Fin m) :
    sgn3 τ y x z = -sgn3 τ x y z := by
  simp only [sgn3, Finset.insert_comm y x, ori_swap x y, neg_mul]
  ac_rfl

theorem sgn3_swap23 (τ : Finset (Fin m) → Bool) (x y z : Fin m) :
    sgn3 τ x z y = -sgn3 τ x y z := by
  simp only [sgn3, Finset.pair_comm z y, ori_swap y z, neg_mul, mul_neg]
  ac_rfl

theorem sgn3_swap13 (τ : Finset (Fin m) → Bool) (x y z : Fin m) :
    sgn3 τ z y x = -sgn3 τ x y z := by
  rw [sgn3_swap12, sgn3_swap23, sgn3_swap12, neg_neg]

theorem sgn3_rot (τ : Finset (Fin m) → Bool) (x y z : Fin m) :
    sgn3 τ y z x = sgn3 τ x y z := by
  rw [sgn3_swap23, sgn3_swap12, neg_neg]

theorem sgn3_ne_zero_iff {τ : Finset (Fin m) → Bool} {x y z : Fin m} :
    sgn3 τ x y z ≠ 0 ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · rintro h
    refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩ <;> subst e <;> simp [sgn3, ori_self]
  · rintro ⟨h1, h2, h3⟩
    simp only [sgn3, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨ori_ne_zero h1, ori_ne_zero h2⟩, ori_ne_zero h3⟩, bsign_ne_zero _⟩

theorem sgn3_of_lt (τ : Finset (Fin m) → Bool) {x y z : Fin m} (h1 : x < y) (h2 : y < z) :
    sgn3 τ x y z = bsign (τ {x, y, z}) := by
  simp [sgn3, ori_of_lt h1, ori_of_lt h2, ori_of_lt (h1.trans h2)]

/-! ### Pulling back along an order embedding -/

/-- The pullback of `τ` along `f` (for an order embedding: the restriction to the image). -/
def pull {k : ℕ} (τ : Finset (Fin m) → Bool) (f : Fin k ↪o Fin m) : Finset (Fin k) → Bool :=
  fun X => τ (X.map f.toEmbedding)

theorem sgn3_pull {k : ℕ} (τ : Finset (Fin m) → Bool) (f : Fin k ↪o Fin m) (x y z : Fin k) :
    sgn3 τ (f x) (f y) (f z) = sgn3 (pull τ f) x y z := by
  simp [sgn3, ori, pull, Finset.map_insert]

theorem isSig_pull {k : ℕ} {τ : Finset (Fin m) → Bool} (hτ : IsSig τ) (f : Fin k ↪o Fin m) :
    IsSig (pull τ f) := by
  intro x₁ x₂ x₃ x₄ h₁ h₂ h₃
  simpa [pull, Finset.map_insert] using
    hτ (f x₁) (f x₂) (f x₃) (f x₄) (f.lt_iff_lt.2 h₁) (f.lt_iff_lt.2 h₂) (f.lt_iff_lt.2 h₃)

/-! ### Grassmann–Plücker relations -/

/-- The three-term Grassmann–Plücker sign condition with pivot `s`. -/
abbrev GP3 (S : Fin m → Fin m → Fin m → SignType) (s a b c d : Fin m) : Prop :=
  GPSigns (S s a b * S s c d) (-(S s a c * S s b d)) (S s a d * S s b c)

/-- Five pairwise distinct elements. -/
abbrev Distinct5 (s a b c d : Fin m) : Prop :=
  s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ s ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-! ### The Grassmann–Plücker relations on `Fin 5` (kernel check in `Fin5Check`) -/

theorem mem_vecs : ∀ ℓ : List Bool, ℓ ∈ vecs ℓ.length
  | [] => by simp [vecs]
  | b :: ℓ => by
    simp only [vecs, List.length_cons, List.mem_flatMap]
    exact ⟨ℓ, mem_vecs ℓ, by cases b <;> simp⟩

theorem check_of {r : List Bool} (hr : r.length = 7) (b₁ b₂ b₃ : Bool) :
    (!sigB (r ++ [b₁, b₂, b₃]) || perms5.all (gpB (r ++ [b₁, b₂, b₃]))) = true := by
  have hm : r ∈ vecs 7 := hr ▸ mem_vecs r
  have e : ∀ L, checkL L = true → ∀ ℓ ∈ L, (!sigB ℓ || perms5.all (gpB ℓ)) = true :=
    fun L h => List.all_eq_true.1 h
  cases b₁ <;> cases b₂ <;> cases b₃
  · exact e _ check_0 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_1 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_2 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_3 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_4 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_5 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_6 _ (List.mem_map.2 ⟨r, hm, rfl⟩)
  · exact e _ check_7 _ (List.mem_map.2 ⟨r, hm, rfl⟩)

theorem mem_perms5 : ∀ s a b c d : Fin 5, Distinct5 s a b c d →
    [s.val, a.val, b.val, c.val, d.val] ∈ perms5 := by
  decide +kernel

/-- The 3-subset of `Fin 5` with code `k`. -/
def decode (k : ℕ) : Finset (Fin 5) := univ.filter fun i => k.testBit i

theorem decode_key : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
    decode (keyN x y z) = {x, y, z} := by
  decide +kernel

theorem key_mem : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → keyN x y z ∈ codes := by
  decide +kernel

theorem tabL_eq (g : ℕ → Bool) {k : ℕ} (hk : k ∈ codes) : tabL (codes.map g) k = g k := by
  simp only [codes, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ori_eq_oriN (x y : Fin m) : ori x y = oriN x y := by
  simp only [ori, oriN, Fin.lt_def]

theorem amoc4_of {a b c d : Bool} (h : AtMostOneChange [a, b, c, d]) : amoc4 a b c d = true := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Every signotope on `Fin 5` satisfies the Grassmann–Plücker relations for distinct elements. -/
theorem gp3_sig_fin5 {τ : Finset (Fin 5) → Bool} (hτ : IsSig τ) {s a b c d : Fin 5}
    (h : Distinct5 s a b c d) : GP3 (sgn3 τ) s a b c d := by
  let ℓ := codes.map fun k => τ (decode k)
  have hg : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → tabL ℓ (keyN x y z) = τ {x, y, z} := by
    intro x y z h1 h2 h3
    rw [tabL_eq _ (key_mem x y z h1 h2 h3), decode_key x y z h1 h2 h3]
  have hS : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z → sgn3 τ x y z = sgnN ℓ x y z := by
    intro x y z h1 h2 h3
    simp only [sgn3, sgnN, ori_eq_oriN, hg x y z h1 h2 h3]
  have hq : ∀ x₁ x₂ x₃ x₄ : ℕ, x₁ < x₂ → x₂ < x₃ → x₃ < x₄ → x₄ < 5 →
      amoc4 (tabL ℓ (keyN x₂ x₃ x₄)) (tabL ℓ (keyN x₁ x₃ x₄)) (tabL ℓ (keyN x₁ x₂ x₄))
        (tabL ℓ (keyN x₁ x₂ x₃)) = true := by
    intro x₁ x₂ x₃ x₄ h₁ h₂ h₃ h₄
    have e : ∀ (x y z : ℕ) (hx : x < 5) (hy : y < 5) (hz : z < 5), x < y → y < z →
        tabL ℓ (keyN x y z) = τ {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} := fun x y z hx hy hz hxy hyz =>
      hg ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ (Fin.ne_of_lt hxy) (Fin.ne_of_lt (hxy.trans hyz))
        (Fin.ne_of_lt hyz)
    rw [e x₂ x₃ x₄ (by omega) (by omega) h₄ h₂ h₃,
      e x₁ x₃ x₄ (by omega) (by omega) h₄ (by omega) h₃,
      e x₁ x₂ x₄ (by omega) (by omega) h₄ h₁ (by omega), e x₁ x₂ x₃ (by omega) (by omega) (by omega)
      h₁ h₂]
    exact amoc4_of (hτ ⟨x₁, by omega⟩ ⟨x₂, by omega⟩ ⟨x₃, by omega⟩ ⟨x₄, h₄⟩ (Fin.mk_lt_mk.2 h₁)
      (Fin.mk_lt_mk.2 h₂) (Fin.mk_lt_mk.2 h₃))
  have hsig : sigB ℓ = true := by
    simp only [sigB, List.all_cons, List.all_nil,
      hq 0 1 2 3 (by omega) (by omega) (by omega) (by omega),
      hq 0 1 2 4 (by omega) (by omega) (by omega) (by omega),
      hq 0 1 3 4 (by omega) (by omega) (by omega) (by omega),
      hq 0 2 3 4 (by omega) (by omega) (by omega) (by omega),
      hq 1 2 3 4 (by omega) (by omega) (by omega) (by omega), Bool.and_self]
  have hc : (!sigB ℓ || perms5.all (gpB ℓ)) = true :=
    check_of (r := [_, _, _, _, _, _, _]) rfl (τ (decode 25)) (τ (decode 26)) (τ (decode 28))
  rw [hsig, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
  have hgp := hc _ (mem_perms5 s a b c d h)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [gpB, decide_eq_true_eq] at hgp
  unfold GP3
  rwa [hS s a b h1 h2 h5, hS s c d h3 h4 h10, hS s a c h1 h3 h6, hS s b d h2 h4 h9,
    hS s a d h1 h4 h7, hS s b c h2 h3 h8]

/-- Five distinct elements lie in the image of an order embedding `Fin 5 ↪o Fin m`. -/
theorem exists_orderEmb {s a b c d : Fin m} (h : Distinct5 s a b c d) :
    ∃ (f : Fin 5 ↪o Fin m) (s' a' b' c' d' : Fin 5),
      f s' = s ∧ f a' = a ∧ f b' = b ∧ f c' = c ∧ f d' = d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hc : ({s, a, b, c, d} : Finset (Fin m)).card = 5 := by
    simp [Finset.card_insert_of_notMem, *]
  let f := Finset.orderEmbOfFin _ hc
  have hr : ∀ x ∈ ({s, a, b, c, d} : Finset (Fin m)), ∃ y, f y = x := fun x hx => by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨s', hs⟩ := hr s (by simp)
  obtain ⟨a', ha⟩ := hr a (by simp)
  obtain ⟨b', hb⟩ := hr b (by simp)
  obtain ⟨c', hc'⟩ := hr c (by simp)
  obtain ⟨d', hd⟩ := hr d (by simp)
  exact ⟨f, s', a', b', c', d', hs, ha, hb, hc', hd⟩

theorem gp3_sig_distinct {τ : Finset (Fin m) → Bool} (hτ : IsSig τ) {s a b c d : Fin m}
    (h : Distinct5 s a b c d) : GP3 (sgn3 τ) s a b c d := by
  obtain ⟨f, s', a', b', c', d', rfl, rfl, rfl, rfl, rfl⟩ := exists_orderEmb h
  have h' : Distinct5 s' a' b' c' d' := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact ⟨fun e => h1 (e ▸ rfl), fun e => h2 (e ▸ rfl), fun e => h3 (e ▸ rfl),
      fun e => h4 (e ▸ rfl), fun e => h5 (e ▸ rfl), fun e => h6 (e ▸ rfl), fun e => h7 (e ▸ rfl),
      fun e => h8 (e ▸ rfl), fun e => h9 (e ▸ rfl), fun e => h10 (e ▸ rfl)⟩
  unfold GP3
  simp only [sgn3_pull]
  exact gp3_sig_fin5 (isSig_pull hτ f) h'

/-- The Grassmann–Plücker relations with a repeated element hold for every alternating map. -/
theorem gp3_of_not_distinct (τ : Finset (Fin m) → Bool) {s a b c d : Fin m}
    (h : ¬Distinct5 s a b c d) : GP3 (sgn3 τ) s a b c d := by
  have z1 : ∀ x y, sgn3 τ x x y = 0 := fun x y => by simp [sgn3, ori_self]
  have z2 : ∀ x y, sgn3 τ x y x = 0 := fun x y => by simp [sgn3, ori_self]
  have z3 : ∀ x y, sgn3 τ x y y = 0 := fun x y => by simp [sgn3, ori_self]
  have sw : ∀ x y z, sgn3 τ x z y = -sgn3 τ x y z := sgn3_swap23 τ
  unfold Distinct5 at h
  unfold GP3
  by_cases e1 : s = a; · rw [e1]; simp [z1, GPSigns]
  by_cases e2 : s = b; · rw [e2]; simp [z1, z2, GPSigns]
  by_cases e3 : s = c; · rw [e3]; simp [z1, z2, GPSigns]
  by_cases e4 : s = d; · rw [e4]; simp [z2, GPSigns]
  by_cases e5 : a = b
  · rw [e5, z3, zero_mul]
    generalize sgn3 τ s b c = u; generalize sgn3 τ s b d = v; revert u v; decide
  by_cases e6 : a = c
  · rw [e6, z3, zero_mul, sw s c b]
    generalize sgn3 τ s c b = u; generalize sgn3 τ s c d = v; revert u v; decide
  by_cases e7 : a = d
  · rw [e7, z3, zero_mul, sw s d b, sw s d c]
    generalize sgn3 τ s d b = u; generalize sgn3 τ s d c = v; revert u v; decide
  by_cases e8 : b = c
  · rw [e8, z3, mul_zero]
    generalize sgn3 τ s a c = u; generalize sgn3 τ s c d = v; revert u v; decide
  by_cases e9 : b = d
  · rw [e9, z3, mul_zero, sw s d c]
    generalize sgn3 τ s a d = u; generalize sgn3 τ s d c = v; revert u v; decide
  have e10 : c = d := by tauto
  rw [e10, z3, mul_zero]
  generalize sgn3 τ s a d = u; generalize sgn3 τ s b d = v; revert u v; decide

theorem gp3_sig {τ : Finset (Fin m) → Bool} (hτ : IsSig τ) (s a b c d : Fin m) :
    GP3 (sgn3 τ) s a b c d := by
  by_cases h : Distinct5 s a b c d
  · exact gp3_sig_distinct hτ h
  · exact gp3_of_not_distinct τ h

/-- A Grassmann–Plücker relation is unchanged if all signs are multiplied by `ε = ±1`. -/
theorem gpSigns_mul {S T : Fin m → Fin m → SignType} (ε : SignType) (hε : ε * ε = 1)
    (h : ∀ x y, T x y = ε * S x y) (a b c d : Fin m)
    (hS : GPSigns (S a b * S c d) (-(S a c * S b d)) (S a d * S b c)) :
    GPSigns (T a b * T c d) (-(T a c * T b d)) (T a d * T b c) := by
  have e : ∀ x y z w, T x y * T z w = S x y * S z w := fun x y z w => by
    rw [h, h, mul_mul_mul_comm, hε, one_mul]
  rwa [e, e, e]

/-! ### The chirotope axioms -/

theorem sigChi_ne_zero_iff {τ : Finset (Fin m) → Bool} {a : Fin 3 → Fin m} :
    sigChi τ a ≠ 0 ↔ a 0 ≠ a 1 ∧ a 0 ≠ a 2 ∧ a 1 ≠ a 2 := sgn3_ne_zero_iff

/-- Among three distinct values one avoids two given elements. -/
theorem exists_avoid {b : Fin 3 → Fin m} (hb : b 0 ≠ b 1 ∧ b 0 ≠ b 2 ∧ b 1 ≠ b 2) (p q : Fin m) :
    ∃ j, b j ≠ p ∧ b j ≠ q := by
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  obtain ⟨n01, n02, n12⟩ := hb
  by_cases e0 : b 0 = p <;> by_cases e1 : b 1 = p <;> by_cases e2 : b 2 = p <;>
    simp_all

/-- Some element differs from two given ones (`m ≥ 3`). -/
theorem exists_ne_ne (hm : 3 ≤ m) (p q : Fin m) : ∃ g, g ≠ p ∧ g ≠ q := by
  by_contra h
  push Not at h
  have : (univ : Finset (Fin m)) ⊆ {p, q} := fun g _ => by
    by_cases e : g = p
    · simp [e]
    · simp [h g e]
  have := card_le_card this
  simp only [card_univ, Fintype.card_fin] at this
  have := card_le_two (a := p) (b := q)
  omega

/-- **A 3-signotope is a chirotope** (rank 3, uniform), for `m ≥ 3`. -/
theorem isChirotope_sigChi (hm : 3 ≤ m) {τ : Finset (Fin m) → Bool} (hτ : IsSig τ) :
    IsChirotope (sigChi τ) where
  alternating a i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [sigChi, Equiv.swap_apply_def] <;>
      first | exact sgn3_swap12 τ _ _ _ | exact sgn3_swap23 τ _ _ _ | exact sgn3_swap13 τ _ _ _
  nonzero := by
    refine ⟨![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], ?_⟩
    rw [sigChi_ne_zero_iff]
    simp [Fin.ext_iff]
  exchange a b ha hb i := by
    rw [sigChi_ne_zero_iff] at ha hb
    simp only [sigChi_ne_zero_iff]
    obtain ⟨h01, h02, h12⟩ := ha
    fin_cases i
    · obtain ⟨j, hj⟩ := exists_avoid hb (a 1) (a 2)
      exact ⟨j, by simp [update, hj, h12]⟩
    · obtain ⟨j, hj⟩ := exists_avoid hb (a 0) (a 2)
      exact ⟨j, by simp [update, Ne.symm hj.1, hj.2, h02]⟩
    · obtain ⟨j, hj⟩ := exists_avoid hb (a 0) (a 1)
      exact ⟨j, by simp [update, Ne.symm hj.1, Ne.symm hj.2, h01]⟩
  gp l i j hij a b c d := by
    intro T
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact gpSigns_mul (S := sgn3 τ (l 2)) 1 rfl
        (fun x y => by simp [T, sigChi]; exact sgn3_rot τ (l 2) x y) a b c d
        (gp3_sig hτ _ a b c d)
    · exact gpSigns_mul (S := sgn3 τ (l 1)) (-1) rfl
        (fun x y => by simp [T, sigChi]; exact sgn3_swap12 τ (l 1) x y) a b c d
        (gp3_sig hτ _ a b c d)
    · exact gpSigns_mul (S := sgn3 τ (l 2)) (-1) rfl
        (fun x y => by
          simp [T, sigChi]; rw [sgn3_swap12, sgn3_rot τ (l 2) x y])
        a b c d (gp3_sig hτ _ a b c d)
    · exact gpSigns_mul (S := sgn3 τ (l 0)) 1 rfl
        (fun x y => by simp [T, sigChi]) a b c d (gp3_sig hτ _ a b c d)
    · exact gpSigns_mul (S := sgn3 τ (l 1)) 1 rfl
        (fun x y => by
          simp [T, sigChi]; rw [sgn3_rot τ x y (l 1), sgn3_rot τ (l 1) x y])
        a b c d (gp3_sig hτ _ a b c d)
    · exact gpSigns_mul (S := sgn3 τ (l 0)) (-1) rfl
        (fun x y => by simp [T, sigChi]; exact sgn3_swap23 τ (l 0) x y) a b c d
        (gp3_sig hτ _ a b c d)

/-- The chirotope of a 3-signotope is simple (`m ≥ 3`). -/
theorem simple_sigChi (hm : 3 ≤ m) (τ : Finset (Fin m) → Bool) : Simple (sigChi τ) := by
  have key : ∀ e f : Fin m, e ≠ f → ∃ a : Fin 3 → Fin m, e ∈ Set.range a ∧ f ∈ Set.range a ∧
      sigChi τ a ≠ 0 := fun e f hef => by
    obtain ⟨g, hge, hgf⟩ := exists_ne_ne hm e f
    exact ⟨![e, f, g], ⟨0, rfl⟩, ⟨1, rfl⟩, by
      rw [sigChi_ne_zero_iff]; exact ⟨hef, Ne.symm hge, Ne.symm hgf⟩⟩
  refine ⟨fun e he => ?_, fun e f ⟨hef, hp⟩ => ?_⟩
  · obtain ⟨f, hfe, -⟩ := exists_ne_ne hm e e
    obtain ⟨a, ha, -, h⟩ := key e f (Ne.symm hfe)
    exact h (he a ha)
  · obtain ⟨a, ha, hb, h⟩ := key e f hef
    exact h (hp a ha hb)

/-! ### Adding the line at infinity -/

/-- `σ` on `Fin n` extended by the element `n` (`Fin.last n`) with sign `+` on all triples
containing it. -/
def extendTop {n : ℕ} (σ : Finset (Fin n) → Bool) : Finset (Fin (n + 1)) → Bool :=
  fun Y => if Fin.last n ∈ Y then true else σ (univ.filter fun i => i.castSucc ∈ Y)

theorem extendTop_castSucc {n : ℕ} (σ : Finset (Fin n) → Bool) (a b c : Fin n) :
    extendTop σ {a.castSucc, b.castSucc, c.castSucc} = σ {a, b, c} := by
  have : (univ.filter fun i : Fin n => i.castSucc ∈
      ({a.castSucc, b.castSucc, c.castSucc} : Finset (Fin (n + 1)))) = {a, b, c} := by
    ext i; simp
  rw [extendTop, if_neg (by simp [eq_comm, Fin.castSucc_ne_last]), this]

theorem extendTop_last {n : ℕ} (σ : Finset (Fin n) → Bool) (a b : Fin (n + 1)) :
    extendTop σ {a, b, Fin.last n} = true := by
  simp [extendTop]

/-- Adding the line at infinity keeps the signotope property. -/
theorem isSig_extendTop {n : ℕ} {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    IsSig (extendTop σ) := by
  intro x₁ x₂ x₃ x₄ h₁ h₂ h₃
  by_cases h : x₄ = Fin.last n
  · subst h
    simp only [extendTop_last]
    cases extendTop σ {x₁, x₂, x₃} <;> decide
  · have hl : ∀ x, x ≤ x₄ → x ≠ Fin.last n := fun x hx e =>
      h (le_antisymm (Fin.le_last _) (e ▸ hx))
    obtain ⟨y₁, rfl⟩ := Fin.exists_castSucc_eq.2 (hl x₁ (h₁.trans (h₂.trans h₃)).le)
    obtain ⟨y₂, rfl⟩ := Fin.exists_castSucc_eq.2 (hl x₂ (h₂.trans h₃).le)
    obtain ⟨y₃, rfl⟩ := Fin.exists_castSucc_eq.2 (hl x₃ h₃.le)
    obtain ⟨y₄, rfl⟩ := Fin.exists_castSucc_eq.2 h
    simp only [extendTop_castSucc]
    exact hσ y₁ y₂ y₃ y₄ (Fin.castSucc_lt_castSucc_iff.1 h₁) (Fin.castSucc_lt_castSucc_iff.1 h₂)
      (Fin.castSucc_lt_castSucc_iff.1 h₃)

end Translate
