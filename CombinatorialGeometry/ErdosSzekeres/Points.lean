/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.CupCap
import OrderTypes.Basic
import Mathlib.Analysis.Convex.Independent
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

/-!
# Erdős–Szekeres for point sets

Source: P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935).

Points are `P : Fin N → ℝ × ℝ`, orientations `OrderTypes.det3` / `OrderTypes.chirotope`, general
position `OrderTypes.Nondegenerate`, convex position Mathlib's `ConvexIndependent ℝ`. A point set
sorted by `x`-coordinate colours its triples by `orientColour` (`true` iff positively oriented);
its monotone paths of colour `true` / `false` are the **cups** / **caps**.

* `four_point`: for `a, b, c, d` sorted by `x`, `abc` and `bcd` positive (negative) imply `abd`
  and `acd` positive (negative); from two Grassmann-Plücker type identities. (This is the
  signotope axiom of the sorted point set, cf. `ErdosSzekeres.sig_rule`.)
* `convexIndependent_of_triples`: points sorted by `x` with all triples positive (or all
  negative) are in convex position.
* `cupCap_points`: cup–cap theorem for point sets in general position sorted by `x`: more than
  `C(k + l, k)` points contain a `(k+2)`-cup or an `(l+2)`-cap, all of whose triples are positive
  (negative).
* `erdosSzekeres_points`: **Erdős–Szekeres theorem**, every set of more than `C(2n-4, n-2)`
  points in general position contains `n` points in convex position (`n ≥ 3`). The points are
  first sorted by a generic direction `x + t y` (no sorting by `x` is assumed).

Tightness of the cup–cap bound is in `ErdosSzekeres.Tight`.
-/

namespace ErdosSzekeres

open OrderTypes

/-- The colouring of the triples by the orientation: `true` iff positively oriented. -/
noncomputable def orientColour {N : ℕ} (P : Fin N → ℝ × ℝ) (i j k : Fin N) : Bool :=
  decide (chirotope P i j k = 1)

lemma orientColour_eq_true {N : ℕ} (P : Fin N → ℝ × ℝ) (i j k : Fin N) :
    orientColour P i j k = true ↔ 0 < det3 (P i) (P j) (P k) := by
  simp [orientColour, chirotope, orient, sign_eq_one_iff]

lemma orientColour_eq_false {N : ℕ} {P : Fin N → ℝ × ℝ} (hP : Nondegenerate P) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    orientColour P i j k = false ↔ det3 (P i) (P j) (P k) < 0 := by
  have h0 := hP i j k hij hik hjk
  simp only [orient] at h0
  simp only [orientColour, chirotope, orient, decide_eq_false_iff_not, sign_eq_one_iff, not_lt]
  constructor
  · intro h
    rcases h.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [h, sign_zero]) h0
  · exact le_of_lt

/-- The linear functional `x + t y`. -/
def lin (t : ℝ) (z : ℝ × ℝ) : ℝ := z.1 + t * z.2

/-- Four points sorted along `x + t y`: if `abc` and `bcd` have orientation `ε`, then so have
`abd` and `acd`. -/
theorem four_point (t ε : ℝ) {a b c d : ℝ × ℝ} (hab : lin t a < lin t b) (hbc : lin t b < lin t c)
    (hcd : lin t c < lin t d) (h1 : 0 < ε * det3 a b c) (h2 : 0 < ε * det3 b c d) :
    0 < ε * det3 a b d ∧ 0 < ε * det3 a c d := by
  unfold lin at *
  have k1 : ((c.1 + t * c.2) - (b.1 + t * b.2)) * (ε * det3 a b d) =
      ((b.1 + t * b.2) - (a.1 + t * a.2)) * (ε * det3 b c d) +
        ((d.1 + t * d.2) - (b.1 + t * b.2)) * (ε * det3 a b c) := by
    simp only [det3_eq]; ring
  have k2 : ((c.1 + t * c.2) - (b.1 + t * b.2)) * (ε * det3 a c d) =
      ((c.1 + t * c.2) - (a.1 + t * a.2)) * (ε * det3 b c d) +
        ((d.1 + t * d.2) - (c.1 + t * c.2)) * (ε * det3 a b c) := by
    simp only [det3_eq]; ring
  constructor
  · refine pos_of_mul_pos_right (k1 ▸ add_pos (mul_pos ?_ h2) (mul_pos ?_ h1)) (by linarith) <;>
      linarith
  · refine pos_of_mul_pos_right (k2 ▸ add_pos (mul_pos ?_ h2) (mul_pos ?_ h1)) (by linarith) <;>
      linarith

/-- A family is convex independent if every member is separated from the others by a convex set. -/
lemma convexIndependent_of_sep {ι : Type*} (q : ι → ℝ × ℝ)
    (h : ∀ i, ∃ C : Set (ℝ × ℝ), Convex ℝ C ∧ q i ∉ C ∧ ∀ j, j ≠ i → q j ∈ C) :
    ConvexIndependent ℝ q := by
  intro s i hi
  by_contra his
  obtain ⟨C, hC, hiC, hjC⟩ := h i
  refine hiC (convexHull_min ?_ hC hi)
  rintro _ ⟨j, hj, rfl⟩
  exact hjC j (by rintro rfl; exact his hj)

/-- Half-planes `{f ≥ 0}` and `{f > 0}` of an affine function are convex. -/
lemma convex_of_affine {f : ℝ × ℝ → ℝ}
    (hf : ∀ x y : ℝ × ℝ, ∀ a : ℝ, f (a • x + (1 - a) • y) = a * f x + (1 - a) * f y) :
    Convex ℝ {z | 0 ≤ f z} ∧ Convex ℝ {z | 0 < f z} := by
  constructor
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [Set.mem_ofPred_eq, hf] at hx hy ⊢
    nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
  · intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [Set.mem_ofPred_eq, hf] at hx hy ⊢
    rcases le_total (f x) (f y) with h | h
    · nlinarith [mul_nonneg hb (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 h)]

lemma lin_affine (t r s : ℝ) (x y : ℝ × ℝ) (a : ℝ) :
    s * (lin t (a • x + (1 - a) • y) - r) = a * (s * (lin t x - r)) + (1 - a) * (s * (lin t y - r)) := by
  simp only [lin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma det3_affine (ε : ℝ) (u w x y : ℝ × ℝ) (a : ℝ) :
    ε * det3 u w (a • x + (1 - a) • y) = a * (ε * det3 u w x) + (1 - a) * (ε * det3 u w y) := by
  simp only [det3_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Points sorted along `x + t y` all of whose triples have orientation `ε` are in convex
position. -/
theorem convexIndependent_of_triples {n : ℕ} (q : Fin n → ℝ × ℝ) (t ε : ℝ)
    (hq : StrictMono fun i => lin t (q i))
    (hall : ∀ i j k : Fin n, i < j → j < k → 0 < ε * det3 (q i) (q j) (q k)) :
    ConvexIndependent ℝ q := by
  refine convexIndependent_of_sep q fun i => ?_
  by_cases h0 : i.val = 0
  · -- the first point: the open half-plane to the right of it
    refine ⟨{z | 0 < 1 * (lin t z - lin t (q i))},
      (convex_of_affine fun x y a => lin_affine t _ 1 x y a).2, by simp, fun j hj => ?_⟩
    have : i < j := by rw [Fin.lt_def]; have := Fin.val_ne_of_ne hj; omega
    simpa using hq this
  by_cases hl : i.val + 1 = n
  · -- the last point: the open half-plane to the left of it
    refine ⟨{z | 0 < (-1) * (lin t z - lin t (q i))},
      (convex_of_affine fun x y a => lin_affine t _ (-1) x y a).2, by simp, fun j hj => ?_⟩
    have : j < i := by rw [Fin.lt_def]; have := Fin.val_ne_of_ne hj; omega
    simpa using hq this
  -- an interior point: the line through its two neighbours
  obtain ⟨i, hi⟩ := i
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by simp at h0; omega⟩
  set u := q ⟨i, by omega⟩
  set w := q ⟨i + 2, by simp at hl; omega⟩
  have cyc : ∀ z, det3 u w z = det3 z u w := fun z => by simp only [det3_eq]; ring
  refine ⟨{z | 0 ≤ ε * det3 u w z}, (convex_of_affine fun x y a => det3_affine ε u w x y a).1,
    ?_, fun j hj => ?_⟩
  · have h := hall ⟨i, by omega⟩ ⟨i + 1, hi⟩ ⟨i + 2, by simp at hl; omega⟩
      (by simp [Fin.lt_def]) (by simp [Fin.lt_def])
    have e : det3 u w (q ⟨i + 1, hi⟩) = - det3 u (q ⟨i + 1, hi⟩) w := by simp only [det3_eq]; ring
    simp only [Set.mem_ofPred_eq, e, not_le]
    linarith
  · obtain ⟨j, hjn⟩ := j
    have hj' : j ≠ i + 1 := fun e => hj (Fin.ext e)
    simp only [Set.mem_ofPred_eq]
    rcases lt_trichotomy j i with hji | rfl | hji
    · rw [cyc]
      refine le_of_lt ?_
      exact hall ⟨j, hjn⟩ ⟨i, by omega⟩ ⟨i + 2, by simp at hl; omega⟩ (by simp [Fin.lt_def, hji])
        (by simp [Fin.lt_def])
    · show 0 ≤ ε * det3 u w u
      rw [show det3 u w u = 0 by simp only [det3_eq]; ring, mul_zero]
    · rcases Nat.lt_or_ge (i + 2) j with hji2 | hji2
      · refine le_of_lt ?_
        exact hall ⟨i, by omega⟩ ⟨i + 2, by simp at hl; omega⟩ ⟨j, hjn⟩ (by simp [Fin.lt_def])
          (by simp [Fin.lt_def, hji2])
      · obtain rfl : j = i + 2 := by omega
        show 0 ≤ ε * det3 u w w
        rw [show det3 u w w = 0 by simp only [det3_eq]; ring, mul_zero]

/-- The four-point rule for the orientation colouring of a point set sorted along `x + t y`, for
both colours (`false` needs general position). -/
lemma orientColour_rule {N : ℕ} {P : Fin N → ℝ × ℝ} {t : ℝ}
    (hP : StrictMono fun i => lin t (P i)) (hnd : Nondegenerate P) (b : Bool) :
    ∀ x y z w : Fin N, x < y → y < z → z < w → orientColour P x y z = b →
      orientColour P y z w = b → orientColour P x y w = b ∧ orientColour P x z w = b := by
  intro x y z w hxy hyz hzw h1 h2
  have hxz := hxy.trans hyz
  have hyw := hyz.trans hzw
  have hxw := hxz.trans hzw
  cases b
  · rw [orientColour_eq_false hnd hxy.ne hxz.ne hyz.ne] at h1
    rw [orientColour_eq_false hnd hyz.ne hyw.ne hzw.ne] at h2
    rw [orientColour_eq_false hnd hxy.ne hxw.ne hyw.ne, orientColour_eq_false hnd hxz.ne hxw.ne hzw.ne]
    have := four_point t (-1) (hP hxy) (hP hyz) (hP hzw) (by linarith) (by linarith)
    constructor <;> linarith [this.1, this.2]
  · rw [orientColour_eq_true] at h1 h2 ⊢
    rw [orientColour_eq_true]
    have := four_point t 1 (hP hxy) (hP hyz) (hP hzw) (by linarith) (by linarith)
    constructor <;> linarith [this.1, this.2]

/-- All triples of a cup (cap) of a point set in general position sorted along `x + t y` are
positively (negatively) oriented, and the cup (cap) is in convex position. -/
lemma monoPath_points {N : ℕ} {P : Fin N → ℝ × ℝ} {t : ℝ} (hP : StrictMono fun i => lin t (P i))
    (hnd : Nondegenerate P) {b : Bool} {p : List (Fin N)} (hp : IsMonoPath (orientColour P) b p) :
    (∀ i j k (hij : i < j) (hjk : j < k) (hk : k < p.length),
      0 < (if b then 1 else -1) * det3 (P p[i]) (P p[j]) (P p[k])) ∧
    ConvexIndependent ℝ (fun i : Fin p.length => P p[i]) := by
  have hall := hp.all_triples (orientColour_rule hP hnd b)
  have hs := fun i j (hij : i < j) (hj : j < p.length) => getElem_lt_of_isChain hp.1 hij hj
  have key : ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < p.length),
      0 < (if b then 1 else -1) * det3 (P p[i]) (P p[j]) (P p[k]) := by
    intro i j k hij hjk hk
    have h := hall i j k hij hjk hk
    cases b
    · rw [orientColour_eq_false hnd (hs i j hij (by omega)).ne (hs i k (by omega) hk).ne
        (hs j k hjk hk).ne] at h
      simp; linarith
    · rw [orientColour_eq_true] at h
      simpa using h
  refine ⟨key, convexIndependent_of_triples _ t _ ?_ fun i j k hij hjk => key _ _ _ hij hjk k.isLt⟩
  intro i j hij
  exact hP (hs i j hij j.isLt)

/-- **Cup–cap theorem for point sets** (Erdős–Szekeres 1935): more than `C(k + l, k)` points in
general position sorted by `x` contain `k + 2` points with all triples positively oriented (a cup)
or `l + 2` points with all triples negatively oriented (a cap). -/
theorem cupCap_points {N : ℕ} (P : Fin N → ℝ × ℝ) (hP : StrictMono fun i => (P i).1)
    (hnd : Nondegenerate P) (k l : ℕ) (hN : (k + l).choose k < N) :
    (∃ p : List (Fin N), p.length = k + 2 ∧ p.IsChain (· < ·) ∧
      ∀ i j m (hij : i < j) (hjm : j < m) (hm : m < p.length), 0 < det3 (P p[i]) (P p[j]) (P p[m])) ∨
    (∃ p : List (Fin N), p.length = l + 2 ∧ p.IsChain (· < ·) ∧
      ∀ i j m (hij : i < j) (hjm : j < m) (hm : m < p.length), det3 (P p[i]) (P p[j]) (P p[m]) < 0) := by
  have hP' : StrictMono fun i => lin 0 (P i) := by simpa [lin] using hP
  rcases cupCap (orientColour P) k l Finset.univ (by simpa using hN) with
    ⟨p, hp, hlen, _⟩ | ⟨p, hp, hlen, _⟩
  · refine Or.inl ⟨p, hlen, hp.1, fun i j m hij hjm hm => ?_⟩
    simpa using (monoPath_points hP' hnd hp).1 i j m hij hjm hm
  · refine Or.inr ⟨p, hlen, hp.1, fun i j m hij hjm hm => ?_⟩
    have := (monoPath_points hP' hnd hp).1 i j m hij hjm hm
    simp at this; linarith

/-- Erdős–Szekeres for points sorted along `x + t y`. -/
theorem erdosSzekeres_sorted {N n : ℕ} (P : Fin N → ℝ × ℝ) (t : ℝ)
    (hP : StrictMono fun i => lin t (P i)) (hnd : Nondegenerate P) (hn : 2 ≤ n)
    (hN : (2 * n - 4).choose (n - 2) < N) :
    ∃ g : Fin n → Fin N, StrictMono g ∧ ConvexIndependent ℝ (P ∘ g) := by
  have hN' : (n + n - 4).choose (n - 2) < N := by rwa [show n + n - 4 = 2 * n - 4 by omega]
  have main : ∀ b, ∀ p, IsMonoPath (orientColour P) b p → p.length = n →
      ∃ g : Fin n → Fin N, StrictMono g ∧ ConvexIndependent ℝ (P ∘ g) := by
    intro b p hp hlen
    subst hlen
    refine ⟨fun i => p[i], fun i j hij => getElem_lt_of_isChain hp.1 hij j.isLt, ?_⟩
    exact (monoPath_points hP hnd hp).2
  rcases cupCap_fin (orientColour P) hn hn hN' with ⟨p, hp, hlen⟩ | ⟨p, hp, hlen⟩
  · exact main _ p hp hlen
  · exact main _ p hp hlen

/-- A direction `x + t y` along which the (distinct) points have distinct values. -/
lemma exists_lin_injective {N : ℕ} {P : Fin N → ℝ × ℝ} (hP : Function.Injective P) :
    ∃ t : ℝ, Function.Injective fun i => lin t (P i) := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image
    fun ij : Fin N × Fin N => -((P ij.1).1 - (P ij.2).1) / ((P ij.1).2 - (P ij.2).2))
  refine ⟨t, fun i j hij => ?_⟩
  simp only [lin] at hij
  by_cases hy : (P i).2 = (P j).2
  · exact hP (Prod.ext (by rw [hy] at hij; linarith) hy)
  · exfalso
    refine ht (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, ?_⟩)
    have hy' : (P i).2 - (P j).2 ≠ 0 := sub_ne_zero.2 hy
    field_simp
    linarith

/-- In general position, at least three points are pairwise distinct. -/
lemma injective_of_nondegenerate {N : ℕ} {P : Fin N → ℝ × ℝ} (hnd : Nondegenerate P)
    (hN : 3 ≤ N) : Function.Injective P := by
  classical
  intro i j hij
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset (Fin N)) := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (Fin N)) ⊆ {i, j})
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have := Finset.card_le_two (a := i) (b := j)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  apply hnd i j k hne (Ne.symm hk.1) (Ne.symm hk.2)
  simp [orient, hij, det3_eq]

/-- **Erdős–Szekeres theorem** (1935): every set of more than `C(2n-4, n-2)` points in general
position in the plane (`n ≥ 3`) contains `n` points in convex position. -/
theorem erdosSzekeres_points {N n : ℕ} (P : Fin N → ℝ × ℝ) (hnd : Nondegenerate P) (hn : 3 ≤ n)
    (hN : (2 * n - 4).choose (n - 2) < N) :
    ∃ g : Fin n → Fin N, Function.Injective g ∧ ConvexIndependent ℝ (P ∘ g) := by
  have h3 : 3 ≤ N := by
    have : 2 ≤ (2 * n - 4).choose (n - 2) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [show 2 * (m + 3) - 4 = (2 * m + 1) + 1 by omega, show m + 3 - 2 = m + 1 by omega,
        Nat.choose_succ_succ]
      exact Nat.add_le_add (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    omega
  obtain ⟨t, ht⟩ := exists_lin_injective (injective_of_nondegenerate hnd h3)
  set σ := Tuple.sort fun i => lin t (P i)
  have hmono : StrictMono fun i => lin t (P (σ i)) :=
    (Tuple.monotone_sort _).strictMono_of_injective (ht.comp σ.injective)
  have hnd' : Nondegenerate (P ∘ σ) := fun a b c hab hac hbc =>
    hnd _ _ _ (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc)
  obtain ⟨g, hg, hc⟩ := erdosSzekeres_sorted (P ∘ σ) t hmono hnd' (by omega) hN
  exact ⟨σ ∘ g, σ.injective.comp hg.injective, hc⟩

end ErdosSzekeres
