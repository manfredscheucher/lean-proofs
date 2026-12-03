/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Timings of 3-signotopes: the wiring diagram as a sweep

A 3-signotope `σ` on `Fin n` encodes a simple Euclidean pseudoline arrangement with the lines
`0, …, n-1` from top to bottom on the left (Felsner–Weil; BFS = Bergold, Felsner, Scheucher,
*An extension theorem for signotopes*, https://arxiv.org/abs/2303.04079, section 1.1). Here this
correspondence is made concrete by a **sweep** (a wiring diagram): a *timing* `t a b` of the
crossings such that for `a < b < c` the crossings come in the order `ab, ac, bc` if `σ(abc) = +` and
`bc, ac, ab` if `σ(abc) = -` (the relation `≺` of BFS section 2).

* `IsTiming σ t`, `exists_timing`: every signotope has a timing (a linear extension of the acyclic
  relation `≺`, `Pca.Great.Sig.prec_irrefl`).
* `isSig_of_mono`: conversely, a consistent timing gives a signotope.
* `Above t s y x`: before time `s` the line `y` is above `x`; `pos t s x` is the number of lines
  above `x` (its position, `0` = top). Positions are distinct (`pos_inj`) and the crossing of `x`
  and `c` swaps two adjacent positions (`pos_cross_*`). The *level* of the crossing `a < b` is
  `pos t (t a b) a`; the set of lines at positions `≤ i` only changes at crossings of level `i`
  (`pos_le_iff`).

The wiring diagram itself is classical (Goodman, *Proof of a conjecture of Burr, Grünbaum and Sloane*,
Discrete Math. 32 (1980)); the formalization via timings is not from the literature.
-/
import Pca.Great.Sig_Twist
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset Function Relation Pca.Great.Sig

namespace Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-- The crossings `ab, ac, bc` of three lines are in increasing or in decreasing order. -/
def Mono3 (t : Fin n → Fin n → ℕ) (a b c : Fin n) : Prop :=
  (t a b < t a c ∧ t a c < t b c) ∨ (t b c < t a c ∧ t a c < t a b)

/-- A **timing** of `σ`: `t a b` is the time of the crossing of `a` and `b`. Distinct crossings get
distinct times, and for `a < b < c` the crossings come in the order `ab, ac, bc` if `σ(abc) = +`,
`bc, ac, ab` otherwise. -/
structure IsTiming (σ : Finset (Fin n) → Bool) (t : Fin n → Fin n → ℕ) : Prop where
  symm : ∀ a b, t a b = t b a
  inj : ∀ a b c d, a ≠ b → c ≠ d → t a b = t c d → a = c ∧ b = d ∨ a = d ∧ b = c
  mono : ∀ a b c, a < b → b < c → Mono3 t a b c
  sign : ∀ a b c, a < b → b < c → σ {a, b, c} = decide (t a b < t a c)

/-! ## Timings and signotopes -/

/-- A consistent timing gives a signotope: the 4-packet condition is a statement about the six
crossing times (`omega`). -/
theorem isSig_of_mono {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}
    (hm : ∀ a b c, a < b → b < c → Mono3 t a b c)
    (hs : ∀ a b c, a < b → b < c → σ {a, b, c} = decide (t a b < t a c)) : IsSig σ := by
  intro x₁ x₂ x₃ x₄ h12 h23 h34
  rw [hs _ _ _ h23 h34, hs _ _ _ (h12.trans h23) h34, hs _ _ _ h12 (h23.trans h34),
    hs _ _ _ h12 h23]
  have m1 := hm _ _ _ h23 h34
  have m2 := hm _ _ _ (h12.trans h23) h34
  have m3 := hm _ _ _ h12 (h23.trans h34)
  have m4 := hm _ _ _ h12 h23
  unfold Mono3 at m1 m2 m3 m4
  by_cases e1 : t x₂ x₃ < t x₂ x₄ <;> by_cases e2 : t x₁ x₃ < t x₁ x₄ <;>
    by_cases e3 : t x₁ x₂ < t x₁ x₄ <;> by_cases e4 : t x₁ x₂ < t x₁ x₃ <;>
    simp only [e1, e2, e3, e4, decide_true, decide_false] <;>
    first | decide | omega

section Exists

variable {σ : Finset (Fin n) → Bool}

/-- The number of strict `≺`-predecessors (BFS section 2, key `Fin.val`). -/
noncomputable def predCount (σ : Finset (Fin n) → Bool) (P : Finset (Fin n)) : ℕ := by
  classical
  exact (univ.filter (fun Q => Prec (key n 0) σ Q P)).card

lemma predCount_lt (hσ : IsSig σ) {P Q : Finset (Fin n)} (h : Step (key n 0) σ P Q) :
    predCount σ P < predCount σ Q := by
  classical
  unfold predCount
  apply card_lt_card
  refine ⟨fun R hR => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hR ⊢
    convert hR.tail h
  · have hP : P ∈ univ.filter (fun R => Prec (key n 0) σ R Q) := by
      simp only [mem_filter, mem_univ, true_and]
      convert TransGen.single h
    have := hsub hP
    simp only [mem_filter, mem_univ, true_and] at this
    have h0 := prec_irrefl hσ (j := 0) (Nat.zero_le n) P
    rw [twist_zero] at h0
    exact h0 (by convert this)

/-- The timing built from `predCount`: lexicographic in (number of predecessors, min, max). -/
noncomputable def tm (σ : Finset (Fin n) → Bool) (a b : Fin n) : ℕ :=
  predCount σ {a, b} * (n * n) + ((min a b).val * n + (max a b).val)

lemma rem_lt (a b : Fin n) : (min a b).val * n + (max a b).val < n * n := by
  have h1 : (min a b).val + 1 ≤ n := (min a b).isLt
  have h2 := (max a b).isLt
  have : ((min a b).val + 1) * n ≤ n * n := Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, one_mul] at this
  omega

lemma eq_of_mul_add {q₁ q₂ r₁ r₂ m : ℕ} (h₁ : r₁ < m) (h₂ : r₂ < m)
    (h : q₁ * m + r₁ = q₂ * m + r₂) : q₁ = q₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy q₁ q₂ with hq | hq | hq
  · have : (q₁ + 1) * m ≤ q₂ * m := Nat.mul_le_mul_right m hq
    rw [Nat.add_mul, one_mul] at this
    omega
  · subst hq; omega
  · have : (q₂ + 1) * m ≤ q₁ * m := Nat.mul_le_mul_right m hq
    rw [Nat.add_mul, one_mul] at this
    omega

lemma tm_lt_of_lt {σ : Finset (Fin n) → Bool} {a b c d : Fin n}
    (h : predCount σ {a, b} < predCount σ {c, d}) : tm σ a b < tm σ c d := by
  unfold tm
  have h1 := rem_lt a b
  have : (predCount σ {a, b} + 1) * (n * n) ≤ predCount σ {c, d} * (n * n) :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, one_mul] at this
  omega

lemma step_of_plus {a b c : Fin n} (hab : a < b) (hbc : b < c) (hs : σ {a, b, c} = true)
    {P Q : Finset (Fin n)} (h : PlusSteps a b c P Q) : Step (key n 0) σ P Q :=
  ⟨a, b, c, by simpa [key_zero] using hab, by simpa [key_zero] using hbc, Or.inl ⟨hs, h⟩⟩

lemma step_of_minus {a b c : Fin n} (hab : a < b) (hbc : b < c) (hs : σ {a, b, c} = false)
    {P Q : Finset (Fin n)} (h : PlusSteps a b c Q P) : Step (key n 0) σ P Q :=
  ⟨a, b, c, by simpa [key_zero] using hab, by simpa [key_zero] using hbc, Or.inr ⟨hs, h⟩⟩

/-- **Every signotope has a timing** (a linear extension of `≺`). -/
theorem exists_timing (hσ : IsSig σ) : ∃ t, IsTiming σ t := by
  refine ⟨tm σ, ⟨fun a b => ?_, fun a b c d hab hcd h => ?_, fun a b c hab hbc => ?_,
    fun a b c hab hbc => ?_⟩⟩
  · unfold tm; rw [Finset.pair_comm, min_comm, max_comm]
  · unfold tm at h
    obtain ⟨-, h2⟩ := eq_of_mul_add (rem_lt a b) (rem_lt c d) h
    obtain ⟨h3, h4⟩ := eq_of_mul_add (max a b).isLt (max c d).isLt h2
    have e1 : (min a b) = (min c d) := Fin.ext h3
    have e2 : (max a b) = (max c d) := Fin.ext h4
    rcases lt_or_gt_of_ne hab with h5 | h5 <;> rcases lt_or_gt_of_ne hcd with h6 | h6
    · rw [min_eq_left h5.le, min_eq_left h6.le] at e1
      rw [max_eq_right h5.le, max_eq_right h6.le] at e2
      exact Or.inl ⟨e1, e2⟩
    · rw [min_eq_left h5.le, min_eq_right h6.le] at e1
      rw [max_eq_right h5.le, max_eq_left h6.le] at e2
      exact Or.inr ⟨e1, e2⟩
    · rw [min_eq_right h5.le, min_eq_left h6.le] at e1
      rw [max_eq_left h5.le, max_eq_right h6.le] at e2
      exact Or.inr ⟨e2, e1⟩
    · rw [min_eq_right h5.le, min_eq_right h6.le] at e1
      rw [max_eq_left h5.le, max_eq_left h6.le] at e2
      exact Or.inl ⟨e2, e1⟩
  · unfold Mono3
    cases hs : σ {a, b, c}
    · right
      exact ⟨tm_lt_of_lt (predCount_lt hσ (step_of_minus hab hbc hs (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        tm_lt_of_lt (predCount_lt hσ (step_of_minus hab hbc hs (Or.inl ⟨rfl, rfl⟩)))⟩
    · left
      exact ⟨tm_lt_of_lt (predCount_lt hσ (step_of_plus hab hbc hs (Or.inl ⟨rfl, rfl⟩))),
        tm_lt_of_lt (predCount_lt hσ (step_of_plus hab hbc hs (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  · cases hs : σ {a, b, c}
    · have := tm_lt_of_lt (predCount_lt hσ (step_of_minus hab hbc hs (Or.inl ⟨rfl, rfl⟩)))
      simp only [Bool.false_eq, decide_eq_false_iff_not, not_lt]
      exact this.le
    · have := tm_lt_of_lt (predCount_lt hσ (step_of_plus hab hbc hs (Or.inl ⟨rfl, rfl⟩)))
      simpa using this

end Exists

/-! ## Positions -/

variable {σ : Finset (Fin n) → Bool} {t : Fin n → Fin n → ℕ}

/-- Before time `s` the line `y` lies above the line `x`: on the left the smaller index is on top,
and the order of the two changes at their crossing. -/
def Above (t : Fin n → Fin n → ℕ) (s : ℕ) (y x : Fin n) : Prop :=
  (y < x ∧ s ≤ t x y) ∨ (x < y ∧ t x y < s)

instance {t : Fin n → Fin n → ℕ} {s : ℕ} {y x : Fin n} : Decidable (Above t s y x) := by
  unfold Above; infer_instance

/-- The **position** of `x` before time `s`: the number of lines above it (`0` = top). -/
def pos (t : Fin n → Fin n → ℕ) (s : ℕ) (x : Fin n) : ℕ := (univ.filter (fun y => Above t s y x)).card

lemma Mono3.symm' (ht : IsTiming σ t) {x y z : Fin n} (h : x < y ∧ y < z ∨ z < y ∧ y < x) :
    (t x y < t x z ∧ t x z < t y z) ∨ (t y z < t x z ∧ t x z < t x y) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ht.mono x y z h1 h2
  · have := ht.mono z y x h1 h2
    unfold Mono3 at this
    rw [ht.symm z y, ht.symm z x, ht.symm y x] at this
    tauto

lemma above_irrefl (x : Fin n) (s : ℕ) : ¬ Above t s x x := by
  simp [Above]

lemma above_asymm (ht : IsTiming σ t) {s : ℕ} {x y : Fin n} (h : Above t s y x) :
    ¬ Above t s x y := by
  unfold Above at *
  rw [ht.symm y x]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rintro (⟨h3, -⟩ | ⟨-, h4⟩)
    · exact absurd h1 (not_lt.2 h3.le)
    · omega
  · rintro (⟨-, h4⟩ | ⟨h3, -⟩)
    · omega
    · exact absurd h1 (not_lt.2 h3.le)

lemma above_total (ht : IsTiming σ t) {s : ℕ} {x y : Fin n} (h : x ≠ y) :
    Above t s y x ∨ Above t s x y := by
  unfold Above
  rw [ht.symm y x]
  rcases lt_or_gt_of_ne h with h1 | h1 <;> rcases Nat.lt_or_ge (t x y) s with h2 | h2
  · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (Or.inl ⟨h1, h2⟩)

/-- Three distinct lines: the crossing of the outer two (by index) is the middle one in time. -/
lemma mid3 (ht : IsTiming σ t) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((x < y ∧ y < z ∨ z < y ∧ y < x) ∧
        ((t x y < t x z ∧ t x z < t y z) ∨ (t y z < t x z ∧ t x z < t x y))) ∨
      ((y < x ∧ x < z ∨ z < x ∧ x < y) ∧
        ((t x y < t y z ∧ t y z < t x z) ∨ (t x z < t y z ∧ t y z < t x y))) ∨
      ((x < z ∧ z < y ∨ y < z ∧ z < x) ∧
        ((t x z < t x y ∧ t x y < t y z) ∨ (t y z < t x y ∧ t x y < t x z))) := by
  have o : (x < y ∧ y < z ∨ z < y ∧ y < x) ∨ (y < x ∧ x < z ∨ z < x ∧ x < y) ∨
      (x < z ∧ z < y ∨ y < z ∧ z < x) := by
    rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hyz with b | b <;>
      rcases lt_or_gt_of_ne hxz with c | c <;> simp only [Fin.lt_def] at * <;> omega
  rcases o with o | o | o
  · exact Or.inl ⟨o, Mono3.symm' ht o⟩
  · have := Mono3.symm' ht o
    rw [ht.symm y x] at this
    exact Or.inr (Or.inl ⟨o, by tauto⟩)
  · have := Mono3.symm' ht o
    rw [ht.symm z y] at this
    exact Or.inr (Or.inr ⟨o, by tauto⟩)

lemma above_trans (ht : IsTiming σ t) {s : ℕ} {x y z : Fin n} (h1 : Above t s z y)
    (h2 : Above t s y x) : Above t s z x := by
  rcases eq_or_ne z x with rfl | hzx
  · exact absurd h2 (above_asymm ht h1)
  have hxy : x ≠ y := by rintro rfl; exact above_irrefl x s h2
  have hyz : y ≠ z := by rintro rfl; exact above_irrefl y s h1
  have m := mid3 ht hxy hzx.symm hyz
  unfold Above at *
  simp only [Fin.lt_def] at *
  omega

lemma pos_lt_of_above (ht : IsTiming σ t) {s : ℕ} {x y : Fin n} (h : Above t s y x) :
    pos t s y < pos t s x := by
  unfold pos
  apply card_lt_card
  refine ⟨fun w hw => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact above_trans ht hw h
  · have hy : y ∈ univ.filter (fun w => Above t s w x) := by simp [h]
    have := hsub hy
    simp only [mem_filter, mem_univ, true_and] at this
    exact above_irrefl y s this

lemma above_of_pos_lt (ht : IsTiming σ t) {s : ℕ} {x y : Fin n} (h : pos t s y < pos t s x) :
    Above t s y x := by
  rcases eq_or_ne x y with rfl | hne
  · omega
  rcases above_total ht hne with h' | h'
  · exact h'
  · have := pos_lt_of_above ht h'
    omega

lemma pos_inj (ht : IsTiming σ t) {s : ℕ} {x y : Fin n} (h : pos t s x = pos t s y) : x = y := by
  by_contra hne
  rcases above_total (s := s) ht hne with h' | h'
  · have := pos_lt_of_above ht h'; omega
  · have := pos_lt_of_above ht h'; omega

lemma pos_lt (s : ℕ) (x : Fin n) : pos t s x < n := by
  unfold pos
  have h1 : univ.filter (fun y => Above t s y x) ⊆ univ.erase x := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    simp only [mem_erase, mem_univ, and_true]
    rintro rfl
    exact above_irrefl y s hy
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at h2
  have := x.isLt
  omega

lemma exists_pos_eq (ht : IsTiming σ t) (s : ℕ) {k : ℕ} (hk : k < n) : ∃ x, pos t s x = k := by
  have hinj : Set.InjOn (pos t s) (univ : Finset (Fin n)) := fun x _ y _ h => pos_inj ht h
  have hsub : univ.image (pos t s) ⊆ range n := by
    intro k hk
    simp only [mem_image, mem_univ, true_and] at hk
    obtain ⟨x, rfl⟩ := hk
    exact mem_range.2 (pos_lt s x)
  have hcard : (univ.image (pos t s)).card = n := by
    rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin]
  have he := eq_of_subset_of_card_le hsub (by rw [hcard, card_range])
  have hk' : k ∈ univ.image (pos t s) := by rw [he]; exact mem_range.2 hk
  simpa using hk'

/-- The position only depends on which crossings of the line are done. -/
lemma pos_const {x : Fin n} {s s' : ℕ} (h : ∀ y, y ≠ x → (t x y < s ↔ t x y < s')) :
    pos t s' x = pos t s x := by
  unfold pos
  congr 1
  apply filter_congr
  intro y _
  rcases eq_or_ne y x with rfl | hy
  · simp [Above]
  · unfold Above
    rw [← Nat.not_lt, ← Nat.not_lt, h y hy]

/-! ## The crossing at time `t a b` -/

/-- No line lies strictly between two lines at the time of their crossing. -/
lemma not_between (ht : IsTiming σ t) {x c : Fin n} (hxc : x ≠ c) (w : Fin n) :
    ¬ (Above t (t x c) w x ∧ Above t (t x c) c w) := by
  rintro ⟨h1, h2⟩
  have hwx : w ≠ x := by rintro rfl; exact above_irrefl w _ h1
  have hwc : w ≠ c := by rintro rfl; exact above_irrefl w _ h2
  have i1 : t x w ≠ t x c := fun h => by
    rcases ht.inj _ _ _ _ hwx.symm hxc h with ⟨-, h⟩ | ⟨h, -⟩
    · exact hwc h
    · exact hxc h
  have i2 : t w c ≠ t x c := fun h => by
    rcases ht.inj _ _ _ _ hwc hxc h with ⟨h, -⟩ | ⟨h, -⟩
    · exact hwx h
    · exact hwc h
  have m := mid3 ht hwx.symm hxc hwc
  unfold Above at h1 h2
  simp only [Fin.lt_def] at *
  omega

/-- The crossing time of `x` and `c` differs from all crossing times of `z ∉ {x, c}`. -/
lemma t_ne_of_notMem (ht : IsTiming σ t) {x c z y : Fin n} (hxc : x ≠ c) (hzx : z ≠ x)
    (hzc : z ≠ c) (hzy : z ≠ y) : t z y ≠ t x c := fun h => by
  rcases ht.inj _ _ _ _ hzy hxc h with ⟨h, -⟩ | ⟨h, -⟩
  · exact hzx h
  · exact hzc h

/-- Lines not involved in a crossing keep their positions. -/
lemma pos_succ_of_ne (ht : IsTiming σ t) {x c z : Fin n} (hxc : x ≠ c) (hzx : z ≠ x)
    (hzc : z ≠ c) : pos t (t x c + 1) z = pos t (t x c) z := by
  apply pos_const
  intro y hy
  have := t_ne_of_notMem ht hxc hzx hzc hy.symm
  omega

lemma filter_above_lt (ht : IsTiming σ t) {a b : Fin n} (hab : a < b) :
    univ.filter (fun w => Above t (t a b) w b) =
      insert a (univ.filter (fun w => Above t (t a b) w a)) := by
  have nb := not_between ht hab.ne'
  rw [ht.symm b a] at nb
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    rcases eq_or_ne w a with rfl | hwa
    · exact Or.inl rfl
    · right
      rcases above_total (s := t a b) ht hwa with h' | h'
      · exact absurd ⟨h, h'⟩ (nb w)
      · exact h'
  · rintro (rfl | h)
    · exact Or.inl ⟨hab, by rw [ht.symm]⟩
    · exact above_trans ht h (Or.inl ⟨hab, by rw [ht.symm]⟩)

/-- At their crossing, `a < b` are adjacent, `a` directly above `b`. -/
lemma pos_cross (ht : IsTiming σ t) {a b : Fin n} (hab : a < b) :
    pos t (t a b) b = pos t (t a b) a + 1 := by
  unfold pos
  rw [filter_above_lt ht hab, card_insert_of_notMem]
  simp only [mem_filter, mem_univ, true_and]
  exact above_irrefl a _

lemma above_succ_iff {s : ℕ} {z w : Fin n} (h : t z w ≠ s) :
    Above t (s + 1) w z ↔ Above t s w z := by
  unfold Above
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

lemma t_ne_t (ht : IsTiming σ t) {z w a b : Fin n} (hzw : z ≠ w) (hab : a ≠ b)
    (h : ¬ (z = a ∧ w = b ∨ z = b ∧ w = a)) : t z w ≠ t a b := fun e => h (ht.inj _ _ _ _ hzw hab e)

/-- After the crossing `a` takes the old position of `b`. -/
lemma pos_cross_a (ht : IsTiming σ t) {a b : Fin n} (hab : a < b) :
    pos t (t a b + 1) a = pos t (t a b) b := by
  rw [pos_cross ht hab]
  unfold pos
  rw [← card_insert_of_notMem (s := univ.filter (fun w => Above t (t a b) w a)) (a := b)]
  · congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    rcases eq_or_ne w b with rfl | hwb
    · simp only [true_or, iff_true]
      exact Or.inr ⟨hab, Nat.lt_succ_self _⟩
    · rcases eq_or_ne w a with rfl | hwa
      · simp [Above, hwb]
      · simp only [hwb, false_or]
        exact above_succ_iff (t_ne_t ht hwa.symm hab.ne (by tauto))
  · simp only [mem_filter, mem_univ, true_and]
    intro h
    exact above_asymm ht h (Or.inl ⟨hab, by rw [ht.symm]⟩)

/-- After the crossing `b` takes the old position of `a`. -/
lemma pos_cross_b (ht : IsTiming σ t) {a b : Fin n} (hab : a < b) :
    pos t (t a b + 1) b = pos t (t a b) a := by
  have hb := pos_cross ht hab
  unfold pos at hb ⊢
  rw [filter_above_lt ht hab, card_insert_of_notMem (by simp [above_irrefl])] at hb
  have : univ.filter (fun w => Above t (t a b + 1) w b) =
      (univ.filter (fun w => Above t (t a b) w b)).erase a := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    rcases eq_or_ne w a with rfl | hwa
    · simp only [ne_eq, not_true_eq_false, false_and, iff_false]
      unfold Above
      rw [ht.symm]
      omega
    · rcases eq_or_ne w b with rfl | hwb
      · simp [Above]
      · simp only [ne_eq, hwa, not_false_eq_true, true_and]
        exact above_succ_iff (t_ne_t ht hwb.symm hab.ne (by tauto))
  rw [this, card_erase_of_mem, filter_above_lt ht hab, card_insert_of_notMem (by simp [above_irrefl])]
  · simp
  · rw [filter_above_lt ht hab]; exact mem_insert_self _ _

/-! ## Levels, the first and the last state -/

/-- The **level** of the crossing `a < b`: the position of `a` (the upper line) just before it. -/
def lev (t : Fin n → Fin n → ℕ) (a b : Fin n) : ℕ := pos t (t a b) a

lemma lev_succ_lt (ht : IsTiming σ t) {a b : Fin n} (hab : a < b) : lev t a b + 1 < n := by
  unfold lev
  rw [← pos_cross ht hab]
  exact pos_lt _ _

/-- Lines not crossed in `[s, s')` keep their position. -/
lemma pos_eq_of_no_cross {x : Fin n} {s s' : ℕ} (hss : s ≤ s')
    (h : ∀ y, y ≠ x → ¬ (s ≤ t x y ∧ t x y < s')) : pos t s' x = pos t s x :=
  pos_const fun y hy => by have := h y hy; omega

/-- The set of lines at positions `≤ i` only changes at crossings of level `i`. -/
lemma pos_le_iff (ht : IsTiming σ t) {i s : ℕ} : ∀ k : ℕ,
    (∀ a b, a < b → s ≤ t a b → t a b < s + k → lev t a b ≠ i) →
    ∀ x, (pos t s x ≤ i ↔ pos t (s + k) x ≤ i)
  | 0, _, _ => Iff.rfl
  | k + 1, h, x => by
    rw [pos_le_iff ht k (fun a b hab h1 h2 => h a b hab h1 (by omega)) x, ← add_assoc]
    by_cases hc : ∃ a b, a < b ∧ t a b = s + k
    · obtain ⟨a, b, hab, he⟩ := hc
      have hl := h a b hab (by omega) (by omega)
      unfold lev at hl
      rw [he] at hl
      have h1 := pos_cross ht hab
      rw [he] at h1
      rcases eq_or_ne x a with rfl | hxa
      · have := pos_cross_a ht hab
        rw [he] at this
        rw [this]
        omega
      rcases eq_or_ne x b with rfl | hxb
      · have := pos_cross_b ht hab
        rw [he] at this
        rw [this]
        omega
      · have := pos_succ_of_ne ht hab.ne hxa hxb
        rw [he] at this
        rw [this]
    · rw [pos_eq_of_no_cross (Nat.le_succ _) fun y hy h' => hc ?_]
      rcases lt_or_gt_of_ne hy with hlt | hlt
      · exact ⟨y, x, hlt, by rw [ht.symm]; omega⟩
      · exact ⟨x, y, hlt, by omega⟩

/-- On the left the lines are ordered by index. -/
lemma pos_zero (x : Fin n) : pos t 0 x = x.val := by
  unfold pos
  have : univ.filter (fun y => Above t 0 y x) = Iio x := by
    ext y
    simp [Above]
  rw [this, Fin.card_Iio]

/-- A time after all crossings. -/
lemma exists_bound (t : Fin n → Fin n → ℕ) : ∃ M, ∀ a b, t a b < M :=
  ⟨∑ p : Fin n × Fin n, t p.1 p.2 + 1, fun a b => Nat.lt_succ_of_le
    (single_le_sum (f := fun p : Fin n × Fin n => t p.1 p.2) (fun _ _ => Nat.zero_le _)
      (mem_univ (a, b)))⟩

/-- On the right the order is reversed. -/
lemma pos_final {M : ℕ} (hM : ∀ a b, t a b < M) (x : Fin n) : pos t M x = n - 1 - x.val := by
  unfold pos
  have : univ.filter (fun y => Above t M y x) = Ioi x := by
    ext y
    rw [mem_filter, mem_Ioi]
    simp only [mem_univ, true_and]
    unfold Above
    have := hM x y
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · omega
      · exact h
    · intro h
      exact Or.inr ⟨h, this⟩
  rw [this, Fin.card_Ioi]

/-- Every level `0, …, n-2` is used. -/
lemma exists_lev (ht : IsTiming σ t) {i : ℕ} (hi : i + 1 < n) :
    ∃ a b, a < b ∧ lev t a b = i := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain ⟨M, hM⟩ := exists_bound t
  have := pos_le_iff ht (s := 0) (i := i) M (fun a b hab _ _ => hne a b hab) ⟨0, by omega⟩
  rw [zero_add, pos_zero, pos_final hM] at this
  simp only [zero_le, true_iff] at this
  omega

end Pca.FlipGraph.PL.FK
