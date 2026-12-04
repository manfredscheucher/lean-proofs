/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.Points
import ErdosSzekeres.Paths
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Tightness of the cup–cap theorem

Source: P. Erdős, G. Szekeres, *On some extremum problems in elementary geometry*, Ann. Univ.
Sci. Budapest. Eötvös Sect. Math. 3–4 (1960/61) (the construction; the upper bound is from 1935).

`cupCap_tight`: for all `k, l` there is a set of `C(k + l, k)` points in general position, sorted
by `x`, without a `(k+2)`-cup and without an `(l+2)`-cap. So the bound of `cupCap_points` (and of
`cupCap` for colourings of triples) is exact. Construction as in ES 1961: `T(k+1, l+1)` is `T(k, l+1)`
followed by a copy of `T(k+1, l)` moved far to the right and very high up, so that every triple
with two points in the left part is a cup and every triple with two points in the right part is
a cap (`glue`, `exists_shift`).
-/

namespace ErdosSzekeres

open OrderTypes Filter

variable {α : Type*} [LinearOrder α] {c : α → α → α → Bool} {b : Bool}

lemma IsMonoPath.tail {x : α} {p : List α} (h : IsMonoPath c b (x :: p)) : IsMonoPath c b p :=
  ⟨h.1.tail, fun i hi => by
    have := h.2 (i + 1) (by simp; omega)
    exact this⟩

lemma IsMonoPath.dropLast {p : List α} (h : IsMonoPath c b p) : IsMonoPath c b p.dropLast :=
  ⟨h.1.dropLast, fun i hi => by
    simp only [List.getElem_dropLast]
    exact h.2 i (by simp at hi; omega)⟩

lemma isMonoPath_map_iff {β : Type*} [LinearOrder β] {e : α → β} (he : StrictMono e)
    {c : β → β → β → Bool} {p : List α} :
    IsMonoPath c b (p.map e) ↔ IsMonoPath (fun x y z => c (e x) (e y) (e z)) b p := by
  unfold IsMonoPath
  rw [List.isChain_map]
  simp only [he.lt_iff_lt, List.length_map, List.getElem_map]

section Glue

variable {a b' : ℕ} (c : Fin (a + b') → Fin (a + b') → Fin (a + b') → Bool)

/-- A cup of a colouring of `Fin (a + b')` in which all triples `x < a ≤ y < z` are caps lies in
the right part, or all its points but the last lie in the left part. -/
lemma cup_split (hLRR : ∀ x y z : Fin (a + b'), x.val < a → a ≤ y.val → y < z → c x y z = false) :
    ∀ p, IsMonoPath c true p → (∀ x ∈ p, a ≤ x.val) ∨ (∀ x ∈ p.dropLast, x.val < a) := by
  intro p
  induction p with
  | nil => intro _; left; simp
  | cons x p ih =>
    intro hp
    have hlt : ∀ y ∈ p, x < y := fun y hy =>
      List.rel_of_pairwise_cons (List.isChain_iff_pairwise.1 hp.1) hy
    by_cases hx : a ≤ x.val
    · left
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hx.trans (Fin.lt_def.1 (hlt y hy)).le
    · right
      rcases ih hp.tail with h | h
      · match p, h, hp with
        | [], _, _ => simp
        | [y], _, _ => simp; omega
        | y :: z :: r, h, hp =>
          exfalso
          have h1 := hp.2 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
          rw [hLRR x y z (by omega) (h y (by simp)) (List.isChain_cons_cons.1 hp.tail.1).1] at h1
          exact Bool.false_ne_true h1
      · rcases p with _ | ⟨y, p⟩
        · simp
        · rw [List.dropLast_cons_of_ne_nil (by simp)]
          intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · omega
          · exact h z hz

/-- A cap of a colouring of `Fin (a + b')` in which all triples `x < y < a ≤ z` are cups lies in
the left part, or all its points but the first lie in the right part. -/
lemma cap_split (hLLR : ∀ x y z : Fin (a + b'), x < y → y.val < a → a ≤ z.val → c x y z = true) :
    ∀ p, IsMonoPath c false p → (∀ x ∈ p, x.val < a) ∨ (∀ x ∈ p.tail, a ≤ x.val) := by
  intro p
  induction p with
  | nil => intro _; left; simp
  | cons x p ih =>
    intro hp
    have hlt : ∀ y ∈ p, x < y := fun y hy =>
      List.rel_of_pairwise_cons (List.isChain_iff_pairwise.1 hp.1) hy
    by_cases hx : a ≤ x.val
    · right
      intro y hy
      exact hx.trans (Fin.lt_def.1 (hlt y hy)).le
    · rcases ih hp.tail with h | h
      · left
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · exact h y hy
      · match p, h, hp, hlt with
        | [], _, _, _ => left; simp; omega
        | [y], _, _, _ =>
          by_cases hy : y.val < a
          · left; simp; omega
          · right; simp; omega
        | y :: z :: r, h, hp, hlt =>
          by_cases hy : y.val < a
          · exfalso
            have h1 := hp.2 0 (by simp)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
            rw [hLLR x y z (hlt y (by simp)) hy (h z (by simp))] at h1
            exact Bool.false_ne_true h1.symm
          · right
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hw
            · omega
            · exact h w hw

lemma restrict_left {p : List (Fin (a + b'))} (hp : IsMonoPath c b p) (h : ∀ x ∈ p, x.val < a) :
    ∃ q : List (Fin a), q.length = p.length ∧
      IsMonoPath (fun x y z => c (Fin.castAdd b' x) (Fin.castAdd b' y) (Fin.castAdd b' z)) b q := by
  obtain ⟨q, rfl⟩ : ∃ q : List (Fin a), q.map (Fin.castAdd b') = p := by
    clear hp
    induction p with
    | nil => exact ⟨[], rfl⟩
    | cons x p ih =>
      obtain ⟨q, hq⟩ := ih (fun y hy => h y (by simp [hy]))
      exact ⟨⟨x, h x (by simp)⟩ :: q, by simp [hq]⟩
  exact ⟨q, by simp,
    (isMonoPath_map_iff (Fin.strictMono_castAdd b')).1 hp⟩

lemma restrict_right {p : List (Fin (a + b'))} (hp : IsMonoPath c b p) (h : ∀ x ∈ p, a ≤ x.val) :
    ∃ q : List (Fin b'), q.length = p.length ∧
      IsMonoPath (fun x y z => c (Fin.natAdd a x) (Fin.natAdd a y) (Fin.natAdd a z)) b q := by
  obtain ⟨q, rfl⟩ : ∃ q : List (Fin b'), q.map (Fin.natAdd a) = p := by
    clear hp
    induction p with
    | nil => exact ⟨[], rfl⟩
    | cons x p ih =>
      obtain ⟨q, hq⟩ := ih (fun y hy => h y (by simp [hy]))
      have hx := h x (by simp)
      exact ⟨⟨x - a, by omega⟩ :: q, by
        rw [List.map_cons, hq]; congr 1; ext; simp only [Fin.val_natAdd]; omega⟩
  exact ⟨q, by simp,
    (isMonoPath_map_iff (Fin.strictMono_natAdd a)).1 hp⟩

/-- Gluing two colourings: if all triples with two points on the left (right) are cups (caps),
the cups of the union have at most one more point than those on the left or as many as those on
the right, and similarly for caps. -/
theorem glue {kc kp : ℕ}
    (hLLR : ∀ x y z : Fin (a + b'), x < y → y.val < a → a ≤ z.val → c x y z = true)
    (hLRR : ∀ x y z : Fin (a + b'), x.val < a → a ≤ y.val → y < z → c x y z = false)
    (hLcup : ∀ q, IsMonoPath (fun x y z => c (Fin.castAdd b' x) (Fin.castAdd b' y)
      (Fin.castAdd b' z)) true q → q.length ≤ kc)
    (hLcap : ∀ q, IsMonoPath (fun x y z => c (Fin.castAdd b' x) (Fin.castAdd b' y)
      (Fin.castAdd b' z)) false q → q.length ≤ kp + 1)
    (hRcup : ∀ q, IsMonoPath (fun x y z => c (Fin.natAdd a x) (Fin.natAdd a y)
      (Fin.natAdd a z)) true q → q.length ≤ kc + 1)
    (hRcap : ∀ q, IsMonoPath (fun x y z => c (Fin.natAdd a x) (Fin.natAdd a y)
      (Fin.natAdd a z)) false q → q.length ≤ kp) :
    (∀ p, IsMonoPath c true p → p.length ≤ kc + 1) ∧
      (∀ p, IsMonoPath c false p → p.length ≤ kp + 1) := by
  constructor
  · intro p hp
    rcases cup_split c hLRR p hp with h | h
    · obtain ⟨q, hq, hq'⟩ := restrict_right c hp h
      exact hq ▸ hRcup q hq'
    · obtain ⟨q, hq, hq'⟩ := restrict_left c hp.dropLast h
      have := hLcup q hq'
      simp only [List.length_dropLast] at hq
      omega
  · intro p hp
    rcases cap_split c hLLR p hp with h | h
    · obtain ⟨q, hq, hq'⟩ := restrict_left c hp h
      exact hq ▸ hLcap q hq'
    · obtain ⟨q, hq, hq'⟩ := restrict_right c (p := p.tail)
        (by rcases p with _ | ⟨x, p⟩; · simpa using hp
            · exact hp.tail) h
      have := hRcap q hq'
      simp only [List.length_tail] at hq
      omega

end Glue

/-! ### Geometry of the construction -/

lemma det3_add (p q r s : ℝ × ℝ) : det3 (p + s) (q + s) (r + s) = det3 p q r := by
  simp only [det3_eq, Prod.fst_add, Prod.snd_add]; ring

/-- General position only needs to be checked on increasing triples. -/
lemma nondegenerate_of_sorted {n : ℕ} {P : Fin n → ℝ × ℝ}
    (h : ∀ x y z : Fin n, x < y → y < z → det3 (P x) (P y) (P z) ≠ 0) : Nondegenerate P := by
  intro x y z hxy hxz hyz
  simp only [orient, ne_eq, sign_eq_zero_iff]
  intro e
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3 <;>
    first
    | (exfalso; simp only [Fin.lt_def] at *; omega)
    | exact h x y z (by assumption) (by assumption) e
    | exact h x z y (by assumption) (by assumption) (by simp only [det3_eq] at e ⊢; linarith)
    | exact h y x z (by assumption) (by assumption) (by simp only [det3_eq] at e ⊢; linarith)
    | exact h y z x (by assumption) (by assumption) (by simp only [det3_eq] at e ⊢; linarith)
    | exact h z x y (by assumption) (by assumption) (by simp only [det3_eq] at e ⊢; linarith)
    | exact h z y x (by assumption) (by assumption) (by simp only [det3_eq] at e ⊢; linarith)

lemma eventually_pos (A B : ℝ) (hB : 0 < B) : ∀ᶠ Y in atTop, 0 < A + Y * B :=
  (eventually_gt_atTop (|A| / B)).mono fun Y hY => by
    have h1 := (div_lt_iff₀ hB).1 hY
    have h2 := neg_abs_le A
    linarith

/-- The shift of the right part: far to the right and high enough. -/
lemma exists_shift {a b' : ℕ} (PL : Fin a → ℝ × ℝ) (PR : Fin b' → ℝ × ℝ)
    (hL : StrictMono fun i => (PL i).1) (hR : StrictMono fun i => (PR i).1) :
    ∃ s : ℝ × ℝ, (∀ i j, (PL i).1 < (PR j + s).1) ∧
      (∀ i j r, i < j → 0 < det3 (PL i) (PL j) (PR r + s)) ∧
      (∀ i r q, r < q → det3 (PL i) (PR r + s) (PR q + s) < 0) := by
  have hX : ∀ᶠ X in atTop, ∀ i j, (PL i).1 < (PR j).1 + X :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_gt_atTop ((PL i).1 - (PR j).1)).mono fun X hX => by linarith
  obtain ⟨X, hX⟩ := hX.exists
  have e1 : ∀ i j r (Y : ℝ), det3 (PL i) (PL j) (PR r + (X, Y)) =
      det3 (PL i) (PL j) (PR r + (X, 0)) + Y * ((PL j).1 - (PL i).1) := by
    intros; simp only [det3_eq, Prod.fst_add, Prod.snd_add]; ring
  have e2 : ∀ i r q (Y : ℝ), det3 (PL i) (PR r + (X, Y)) (PR q + (X, Y)) =
      -(-det3 (PL i) (PR r + (X, 0)) (PR q + (X, 0)) + Y * ((PR q).1 - (PR r).1)) := by
    intros; simp only [det3_eq, Prod.fst_add, Prod.snd_add]; ring
  have hY1 : ∀ᶠ Y in atTop, ∀ i j r, i < j → 0 < det3 (PL i) (PL j) (PR r + (X, Y)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun r => ?_
    by_cases hij : i < j
    · have hB : 0 < (PL j).1 - (PL i).1 := by have := hL hij; simp only at this; linarith
      exact (eventually_pos (det3 (PL i) (PL j) (PR r + (X, 0))) _ hB).mono
        fun Y hY _ => by rw [e1]; exact hY
    · exact Eventually.of_forall fun Y h => absurd h hij
  have hY2 : ∀ᶠ Y in atTop, ∀ i r q, r < q →
      det3 (PL i) (PR r + (X, Y)) (PR q + (X, Y)) < 0 := by
    refine eventually_all.2 fun i => eventually_all.2 fun r => eventually_all.2 fun q => ?_
    by_cases hrq : r < q
    · have hB : 0 < (PR q).1 - (PR r).1 := by have := hR hrq; simp only at this; linarith
      exact (eventually_pos (-det3 (PL i) (PR r + (X, 0)) (PR q + (X, 0))) _ hB).mono
        fun Y hY _ => by rw [e2]; linarith
    · exact Eventually.of_forall fun Y h => absurd h hrq
  obtain ⟨Y, h1, h2⟩ := (hY1.and hY2).exists
  exact ⟨(X, Y), fun i j => by simpa using hX i j, h1, h2⟩

/-- A set of at most one point has no monotone path with more than one point. -/
lemma tight_base {N : ℕ} (hN : N ≤ 1) :
    ∃ P : Fin N → ℝ × ℝ, StrictMono (fun i => (P i).1) ∧ Nondegenerate P ∧
      (∀ p, IsMonoPath (orientColour P) true p → p.length ≤ 1) ∧
      (∀ p, IsMonoPath (orientColour P) false p → p.length ≤ 1) := by
  refine ⟨fun _ => 0, fun x y h => by rw [Fin.lt_def] at h; omega,
    fun x y _ h _ _ => absurd (Fin.ext (by omega)) h, fun p hp => ?_, fun p hp => ?_⟩ <;>
  exact (length_le_of_isChain_lt (fun _ _ h => h) hp.1).trans hN

section Step

variable {a b' : ℕ}

lemma castAdd_lt_natAdd (x : Fin a) (y : Fin b') : Fin.castAdd b' x < Fin.natAdd a y := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

lemma not_natAdd_lt_castAdd (x : Fin b') (y : Fin a) : ¬ Fin.natAdd a x < Fin.castAdd b' y := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

/-- The induction step of the construction: `PL` followed by `PR` shifted far to the right and
high up. -/
lemma tight_step {kc kp : ℕ} (PL : Fin a → ℝ × ℝ) (PR : Fin b' → ℝ × ℝ)
    (hL1 : StrictMono fun i => (PL i).1) (hL2 : Nondegenerate PL)
    (hL3 : ∀ p, IsMonoPath (orientColour PL) true p → p.length ≤ kc)
    (hL4 : ∀ p, IsMonoPath (orientColour PL) false p → p.length ≤ kp + 1)
    (hR1 : StrictMono fun i => (PR i).1) (hR2 : Nondegenerate PR)
    (hR3 : ∀ p, IsMonoPath (orientColour PR) true p → p.length ≤ kc + 1)
    (hR4 : ∀ p, IsMonoPath (orientColour PR) false p → p.length ≤ kp) :
    ∃ P : Fin (a + b') → ℝ × ℝ, StrictMono (fun i => (P i).1) ∧ Nondegenerate P ∧
      (∀ p, IsMonoPath (orientColour P) true p → p.length ≤ kc + 1) ∧
      (∀ p, IsMonoPath (orientColour P) false p → p.length ≤ kp + 1) := by
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_shift PL PR hL1 hR1
  let P : Fin (a + b') → ℝ × ℝ := Fin.append PL (fun j => PR j + s)
  have hPL : ∀ i, P (Fin.castAdd b' i) = PL i := fun i => Fin.append_left _ _ i
  have hPR : ∀ j, P (Fin.natAdd a j) = PR j + s := fun j => Fin.append_right _ _ j
  have ltL := fun x y : Fin a => (Fin.strictMono_castAdd b').lt_iff_lt (a := x) (b := y)
  have ltR := fun x y : Fin b' => Fin.natAdd_lt_natAdd_iff a (i := x) (j := y)
  -- sorted by `x`
  have hsort : StrictMono fun i => (P i).1 := by
    intro x y hxy
    induction x using Fin.addCases with
    | left x =>
      induction y using Fin.addCases with
      | left y => simp only [hPL]; exact hL1 ((ltL x y).1 hxy)
      | right y => simp only [hPL, hPR]; exact hs1 x y
    | right x =>
      induction y using Fin.addCases with
      | left y => exact absurd hxy (not_natAdd_lt_castAdd x y)
      | right y =>
        simp only [hPR, Prod.fst_add, add_lt_add_iff_right]
        exact hR1 ((ltR x y).1 hxy)
  -- triples with two points on the right are caps
  have capR : ∀ (x : Fin a) (y z : Fin b'), y < z → det3 (P (Fin.castAdd b' x))
      (P (Fin.natAdd a y)) (P (Fin.natAdd a z)) < 0 := fun x y z h => by
    simp only [hPL, hPR]; exact hs3 x y z h
  have hLLR : ∀ x y z : Fin (a + b'), x < y → y.val < a → a ≤ z.val →
      orientColour P x y z = true := by
    intro x y z hxy hy hz
    rw [orientColour_eq_true]
    induction x using Fin.addCases with
    | right x => rw [Fin.lt_def, Fin.val_natAdd] at hxy; omega
    | left x =>
    induction y using Fin.addCases with
    | right y => rw [Fin.val_natAdd] at hy; omega
    | left y =>
    induction z using Fin.addCases with
    | left z => rw [Fin.val_castAdd] at hz; omega
    | right z => simp only [hPL, hPR]; exact hs2 x y z ((ltL x y).1 hxy)
  have hLRR : ∀ x y z : Fin (a + b'), x.val < a → a ≤ y.val → y < z →
      orientColour P x y z = false := by
    intro x y z hx hy hyz
    rw [← Bool.not_eq_true, orientColour_eq_true, not_lt]
    induction x using Fin.addCases with
    | right x => rw [Fin.val_natAdd] at hx; omega
    | left x =>
    induction y using Fin.addCases with
    | left y => rw [Fin.val_castAdd] at hy; omega
    | right y =>
    induction z using Fin.addCases with
    | left z => exact absurd hyz (not_natAdd_lt_castAdd y z)
    | right z => exact (capR x y z ((ltR y z).1 hyz)).le
  -- the two parts
  have cL : (fun x y z => orientColour P (Fin.castAdd b' x) (Fin.castAdd b' y)
      (Fin.castAdd b' z)) = orientColour PL := by
    funext x y z; simp only [orientColour, chirotope, hPL]; congr
  have cR : (fun x y z => orientColour P (Fin.natAdd a x) (Fin.natAdd a y)
      (Fin.natAdd a z)) = orientColour PR := by
    funext x y z; simp only [orientColour, chirotope, orient, hPR, det3_add]; congr
  obtain ⟨gcup, gcap⟩ := glue (orientColour P) (kc := kc) (kp := kp) hLLR hLRR
    (by rw [cL]; exact hL3) (by rw [cL]; exact hL4) (by rw [cR]; exact hR3) (by rw [cR]; exact hR4)
  -- general position
  have hnd : Nondegenerate P := by
    refine nondegenerate_of_sorted fun x y z hxy hyz => ?_
    induction x using Fin.addCases with
    | right x =>
      induction y using Fin.addCases with
      | left y => exact absurd hxy (not_natAdd_lt_castAdd x y)
      | right y =>
      induction z using Fin.addCases with
      | left z => exact absurd hyz (not_natAdd_lt_castAdd y z)
      | right z =>
        simp only [hPR, det3_add]
        have := hR2 x y z (fun e => by subst e; exact lt_irrefl _ hxy)
          (fun e => by subst e; exact lt_asymm hxy hyz)
          (fun e => by subst e; exact lt_irrefl _ hyz)
        simpa [orient] using this
    | left x =>
      induction y using Fin.addCases with
      | right y =>
        induction z using Fin.addCases with
        | left z => exact absurd hyz (not_natAdd_lt_castAdd y z)
        | right z => exact (capR x y z ((ltR y z).1 hyz)).ne
      | left y =>
        induction z using Fin.addCases with
        | right z =>
          have := (orientColour_eq_true P _ _ _).1 (hLLR _ _ (Fin.natAdd a z) hxy
            (by rw [Fin.val_castAdd]; omega) (by rw [Fin.val_natAdd]; omega))
          exact this.ne'
        | left z =>
          simp only [hPL]
          have hxy' := (ltL x y).1 hxy
          have hyz' := (ltL y z).1 hyz
          have := hL2 x y z hxy'.ne (hxy'.trans hyz').ne hyz'.ne
          simpa [orient] using this
  exact ⟨P, hsort, hnd, gcup, gcap⟩

end Step

/-- **Tightness of the cup–cap theorem** (Erdős–Szekeres 1960/61): a set of `C(k + l, k)` points in
general position, sorted by `x`, with no cup of `k + 2` points and no cap of `l + 2` points. -/
theorem cupCap_tight (k l : ℕ) :
    ∃ P : Fin ((k + l).choose k) → ℝ × ℝ, StrictMono (fun i => (P i).1) ∧ Nondegenerate P ∧
      (∀ p, IsMonoPath (orientColour P) true p → p.length ≤ k + 1) ∧
      (∀ p, IsMonoPath (orientColour P) false p → p.length ≤ l + 1) := by
  induction k generalizing l with
  | zero =>
    obtain ⟨P, h1, h2, h3, h4⟩ := tight_base (N := (0 + l).choose 0) (by simp)
    exact ⟨P, h1, h2, h3, fun p hp => (h4 p hp).trans (by omega)⟩
  | succ k ihk =>
    induction l with
    | zero =>
      obtain ⟨P, h1, h2, h3, h4⟩ := tight_base (N := (k + 1 + 0).choose (k + 1)) (by simp)
      exact ⟨P, h1, h2, fun p hp => (h3 p hp).trans (by omega), h4⟩
    | succ l ihl =>
      obtain ⟨PL, hL1, hL2, hL3, hL4⟩ := ihk (l + 1)
      obtain ⟨PR, hR1, hR2, hR3, hR4⟩ := ihl
      obtain ⟨P, h1, h2, h3, h4⟩ := tight_step (kc := k + 1) (kp := l + 1) PL PR hL1 hL2 hL3 hL4
        hR1 hR2 hR3 hR4
      have hC : (k + 1 + (l + 1)).choose (k + 1) =
          (k + (l + 1)).choose k + (k + 1 + l).choose (k + 1) := by
        rw [show k + 1 + (l + 1) = (k + l + 1) + 1 by omega, Nat.choose_succ_succ,
          show k + (l + 1) = k + l + 1 by omega, show k + 1 + l = k + l + 1 by omega]
      have hc : StrictMono (Fin.cast hC) := fun x y h => (Fin.cast_lt_cast hC).2 h
      refine ⟨P ∘ Fin.cast hC, h1.comp hc, fun x y z hxy hxz hyz =>
          h2 _ _ _ (hc.injective.ne hxy) (hc.injective.ne hxz) (hc.injective.ne hyz),
        fun p hp => ?_, fun p hp => ?_⟩
      · simpa using h3 (p.map (Fin.cast hC)) ((isMonoPath_map_iff hc).2 hp)
      · simpa using h4 (p.map (Fin.cast hC)) ((isMonoPath_map_iff hc).2 hp)

/-- Tightness for colourings of triples: a 2-colouring of the triples of `C(k + l, k)` elements
without a monotone path of colour `true` with `k + 2` elements or of colour `false` with `l + 2`
elements (the orientations of `cupCap_tight`). -/
theorem cupCap_tight_colouring (k l : ℕ) :
    ∃ c : Fin ((k + l).choose k) → Fin ((k + l).choose k) → Fin ((k + l).choose k) → Bool,
      (∀ p, IsMonoPath c true p → p.length ≤ k + 1) ∧
      (∀ p, IsMonoPath c false p → p.length ≤ l + 1) := by
  obtain ⟨P, -, -, h1, h2⟩ := cupCap_tight k l
  exact ⟨_, h1, h2⟩

end ErdosSzekeres
