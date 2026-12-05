/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ConvexCount.Holes

/-!
# The incremental evaluation (recursion (2))

Mitchell, Rote, Sundaram and Woeginger evaluate the sum in recursion (3) incrementally: for fixed
`s` and `q`, the points `p` that can precede `q` are swept in angular order about `q`, and each
point `r` that can follow `q` is added once. Here the candidates `p` (direction `q - p`) and `r`
(direction `r - q`) around `q` are sorted together by direction (`around`, one `mergeSort` per
pair `s, q`); all these directions lie in the open half-plane left of `s → q`. Then `r` may follow
the edge `p q` (`pos p q r`) iff the direction of `r` comes after the direction of `p`, so one
sweep from the end (`sweep`) produces the whole column `q` of the next level. Per level and
lowest point `s` this takes `O(n²)` steps, in total `O(k n³)` plus `O(n³ log n)` for the sorting
(the paper sorts in `O(n²)` per `s` with the dual line arrangement); the empty-triangle tests take
`O(n⁴)` in total (the paper uses the `O(1)` query structure of Eppstein et al.). No step count is
formalized.

The tables are stored by columns: `C[q][p]` is the value for the pair `p q`. Only the entries of
valid first edges (`first s p q`) are guaranteed to agree with `g`/`gEmpty`; these are the only
ones the recursion and the final sum read (`countInc_eq`, `countEmptyInc_eq`).
-/

namespace ConvexCount

open OrderTypes Finset

namespace Oracle

variable {n : ℕ} (O : Oracle n)

/-- `x` comes before `y` in the angular order of the directions `q - p` (for `inl p`) and `r - q`
(for `inr r`). -/
def before (q : Fin n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Bool
  | .inl a, .inl b => O.pos q a b
  | .inl p, .inr r => O.pos p q r
  | .inr r, .inl p => O.pos r q p
  | .inr a, .inr b => O.pos q a b

/-- `p` can precede `q` (after the lowest vertex `s`). -/
def validP (s q p : Fin n) : Bool := O.above s p && O.pos s p q

/-- `r` can follow `q`. -/
def validR (s q r : Fin n) : Bool := O.above s r && O.pos s q r

/-- The candidates around `q`, sorted by direction. -/
def around (s q : Fin n) : List (Fin n ⊕ Fin n) :=
  (((List.finRange n).filter (O.validP s q)).map Sum.inl ++
    ((List.finRange n).filter (O.validR s q)).map Sum.inr).mergeSort
    fun x y => O.before q x y || decide (x = y)

/-- Sweep from the end: the values `Σ w r` over the `r` after each `p`, and the total. -/
def sweep (w : Fin n → ℕ) : List (Fin n ⊕ Fin n) → List (Fin n × ℕ) × ℕ
  | [] => ([], 0)
  | .inl p :: t => let res := sweep w t; ((p, res.2) :: res.1, res.2)
  | .inr r :: t => let res := sweep w t; (res.1, res.2 + w r)

/-- The column with the given entries (`0` elsewhere). -/
def colOf (A : List (Fin n × ℕ)) : Array ℕ :=
  A.foldl (fun a pv => a.set! pv.1 pv.2) (Array.replicate n 0)

/-- One level: column `q` from the sweep around `q`, reading `w r = C[r][q]` (the previous
level's value of the pair `q r`). -/
def incStep (ar : Array (List (Fin n ⊕ Fin n))) (C : Array (Array ℕ)) : Array (Array ℕ) :=
  Array.ofFn fun q : Fin n => colOf (sweep (fun r => get C r q) (ar.getD q []) ).1

/-- The column tables of all levels. -/
def incTable (ar : Array (List (Fin n ⊕ Fin n))) : ℕ → Array (Array ℕ)
  | 0 => tab (n := n) fun _ _ => 1
  | m + 1 => incStep ar (incTable ar m)

/-- `count k`, evaluated incrementally. -/
def countInc (k : ℕ) : ℕ :=
  ∑ s, let C := incTable (Array.ofFn (O.around s)) (k - 3)
    ∑ p, ∑ q, if O.first s p q then get C q p else 0

/-- The empty-triangle table of `s` (by columns), as `0`/`1`. -/
def emptyTab (s : Fin n) : Array (Array ℕ) :=
  tab fun q p => if O.emptyTri s p q then 1 else 0

theorem get_emptyTab (s q p : Fin n) :
    get (O.emptyTab s) q p = if O.emptyTri s p q then 1 else 0 := get_tab _ _ _

/-- One level of the empty version. -/
def incStepEmpty (ar : Array (List (Fin n ⊕ Fin n))) (E C : Array (Array ℕ)) :
    Array (Array ℕ) :=
  Array.ofFn fun q : Fin n =>
    let c := colOf (sweep (fun r => get C r q) (ar.getD q [])).1
    Array.ofFn fun p : Fin n => c.getD p 0 * get E q p

/-- The column tables of the empty version. -/
def incTableEmpty (ar : Array (List (Fin n ⊕ Fin n))) (E : Array (Array ℕ)) :
    ℕ → Array (Array ℕ)
  | 0 => E
  | m + 1 => incStepEmpty ar E (incTableEmpty ar E m)

/-- `countEmpty k`, evaluated incrementally. -/
def countEmptyInc (k : ℕ) : ℕ :=
  ∑ s, let C := incTableEmpty (Array.ofFn (O.around s)) (O.emptyTab s) (k - 3)
    ∑ p, ∑ q, if O.first s p q then get C q p else 0

/-! ### The sweep -/

/-- The sum of `w r` over the entries `inr r`. -/
def sumR (w : Fin n → ℕ) (l : List (Fin n ⊕ Fin n)) : ℕ := (l.map (Sum.elim (fun _ => 0) w)).sum

theorem sweep_snd (w : Fin n → ℕ) : ∀ l, (sweep w l).2 = sumR w l
  | [] => rfl
  | .inl _ :: t => by simp [sweep, sumR, sweep_snd w t]
  | .inr _ :: t => by simp [sweep, sumR, sweep_snd w t, add_comm]

theorem mem_sweep_fst (w : Fin n → ℕ) {p : Fin n} {v : ℕ} : ∀ {l : List (Fin n ⊕ Fin n)},
    (p, v) ∈ (sweep w l).1 ↔ ∃ l₁ l₂, l = l₁ ++ .inl p :: l₂ ∧ v = sumR w l₂
  | [] => by simp [sweep]
  | .inl a :: t => by
    simp only [sweep, List.mem_cons, Prod.mk.injEq, mem_sweep_fst w, sweep_snd,
      List.cons_eq_append_iff]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨l₁, l₂, rfl, rfl⟩)
      · exact ⟨[], t, Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨.inl a :: l₁, l₂, Or.inr ⟨l₁, rfl, rfl⟩, rfl⟩
    · rintro ⟨l₁, l₂, (⟨rfl, h⟩ | ⟨l₁', rfl, rfl⟩), rfl⟩
      · simp only [List.cons.injEq, Sum.inl.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨l₁', l₂, rfl, rfl⟩
  | .inr a :: t => by
    simp only [sweep, mem_sweep_fst w, List.cons_eq_append_iff]
    constructor
    · rintro ⟨l₁, l₂, rfl, rfl⟩
      exact ⟨.inr a :: l₁, l₂, Or.inr ⟨l₁, rfl, rfl⟩, rfl⟩
    · rintro ⟨l₁, l₂, (⟨rfl, h⟩ | ⟨l₁', rfl, rfl⟩), rfl⟩
      · simp at h
      · exact ⟨l₁', l₂, rfl, rfl⟩

theorem sweep_fst_keys (w : Fin n → ℕ) : ∀ l,
    (sweep w l).1.map Prod.fst = l.filterMap Sum.getLeft?
  | [] => rfl
  | .inl _ :: t => by simp [sweep, sweep_fst_keys w t]
  | .inr _ :: t => by simp [sweep, sweep_fst_keys w t, List.filterMap_cons]

open Classical in
theorem sumR_eq (w : Fin n → ℕ) : ∀ {l : List (Fin n ⊕ Fin n)}, l.Nodup →
    sumR w l = ∑ r : Fin n, if Sum.inr r ∈ l then w r else 0
  | [], _ => by simp [sumR]
  | .inl a :: t, h => by
    have := sumR_eq w (List.nodup_cons.1 h).2
    simp only [sumR, List.map_cons, Sum.elim_inl, List.sum_cons, zero_add] at this ⊢
    simpa using this
  | .inr a :: t, h => by
    have ht := sumR_eq w (List.nodup_cons.1 h).2
    have ha := (List.nodup_cons.1 h).1
    simp only [sumR, List.map_cons, Sum.elim_inr, List.sum_cons] at ht ⊢
    rw [ht]
    have e : ∀ r : Fin n, (if Sum.inr r ∈ Sum.inr a :: t then w r else 0) =
        (if r = a then w r else 0) + (if Sum.inr r ∈ t then w r else 0) := fun r => by
      by_cases hr : r = a
      · subst hr; simp [ha]
      · simp [hr]
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem colOf_getD (A : List (Fin n × ℕ)) (hA : (A.map Prod.fst).Nodup) {p : Fin n} {v : ℕ}
    (h : (p, v) ∈ A) : (colOf A).getD p 0 = v := by
  suffices ∀ (A : List (Fin n × ℕ)) (a : Array ℕ), a.size = n → (A.map Prod.fst).Nodup →
      (∀ w, (p, w) ∈ A → (A.foldl (fun a pv => a.set! pv.1 pv.2) a).getD p 0 = w) ∧
      (p ∉ A.map Prod.fst → (A.foldl (fun a pv => a.set! pv.1 pv.2) a).getD p 0 = a.getD p 0) by
    exact (this A _ (by simp) hA).1 v h
  intro A
  induction A with
  | nil => simp
  | cons pv A ih =>
    intro a ha hA
    obtain ⟨hpv, hA⟩ := List.nodup_cons.1 hA
    have ha' : (a.set! pv.1 pv.2).size = n := by simp [ha]
    obtain ⟨ih1, ih2⟩ := ih _ ha' hA
    simp only [List.foldl_cons]
    refine ⟨fun w hw => ?_, fun hp => ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · rw [ih2 hpv]
        simp [Array.getD_eq_getD_getElem?, ha]
      · exact ih1 w hw
    · simp only [List.map_cons, List.mem_cons, not_or] at hp
      rw [ih2 hp.2]
      simp [Array.getD_eq_getD_getElem?, Ne.symm (Fin.val_ne_of_ne hp.1)]

end Oracle

/-! ### Correctness for real point sets -/

variable {n : ℕ} {P : Fin n → ℝ × ℝ}

/-- The direction of a candidate around `q`: `q - p` for `inl p`, `r - q` for `inr r`. -/
def dir (P : Fin n → ℝ × ℝ) (q : Fin n) : Fin n ⊕ Fin n → ℝ × ℝ
  | .inl p => P q - P p
  | .inr r => P r - P q

/-- The determinant of two vectors. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem before_iff {q : Fin n} {x y : Fin n ⊕ Fin n} :
    (realOracle P).before q x y = true ↔ 0 < det2 (dir P q x) (dir P q y) := by
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [Oracle.before, realOracle, dir, decide_eq_true_eq] <;>
    rw [iff_iff_eq] <;> congr 1 <;> simp only [det2, det3_eq, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem mem_around {s q : Fin n} {x : Fin n ⊕ Fin n} : x ∈ (realOracle P).around s q ↔
    (∃ p, (realOracle P).validP s q p = true ∧ x = .inl p) ∨
      (∃ r, (realOracle P).validR s q r = true ∧ x = .inr r) := by
  simp only [Oracle.around, List.mem_mergeSort, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩

/-- All candidate directions lie in the open half-plane left of `s → q`. -/
theorem dir_half {s q : Fin n} {x : Fin n ⊕ Fin n} (hx : x ∈ (realOracle P).around s q) :
    0 < det2 (P q - P s) (dir P q x) := by
  rcases mem_around.1 hx with ⟨p, hp, rfl⟩ | ⟨r, hr, rfl⟩
  · simp only [Oracle.validP, realOracle, Bool.and_eq_true, decide_eq_true_eq] at hp
    have e : det2 (P q - P s) (dir P q (.inl p)) = det3 (P s) (P p) (P q) := by
      simp only [dir, det2, det3_eq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]; exact hp.2
  · simp only [Oracle.validR, realOracle, Bool.and_eq_true, decide_eq_true_eq] at hr
    have e : det2 (P q - P s) (dir P q (.inr r)) = det3 (P s) (P q) (P r) := by
      simp only [dir, det2, det3_eq, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]; exact hr.2

theorem det2_trans {e a b c : ℝ × ℝ} (ha : 0 < det2 e a) (hb : 0 < det2 e b) (hc : 0 < det2 e c)
    (hab : 0 < det2 a b) (hbc : 0 < det2 b c) : 0 < det2 a c := by
  have k : det2 e b * det2 a c = det2 e a * det2 b c + det2 e c * det2 a b := by
    simp only [det2]; ring
  exact pos_of_mul_pos_right (k ▸ add_pos (mul_pos ha hbc) (mul_pos hc hab)) hb.le

theorem det2_antisymm (u v : ℝ × ℝ) : det2 v u = -det2 u v := by simp only [det2]; ring

/-- In general position, distinct candidates have distinct directions. -/
theorem det2_ne_zero (hP : Nondegenerate P) {s q : Fin n} {x y : Fin n ⊕ Fin n}
    (hx : x ∈ (realOracle P).around s q) (hy : y ∈ (realOracle P).around s q) (hxy : x ≠ y) :
    det2 (dir P q x) (dir P q y) ≠ 0 := by
  have hnd : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → det3 (P a) (P b) (P c) ≠ 0 :=
    fun a b c hab hac hbc h => hP a b c hab hac hbc (by simp [orient, h])
  have z : ∀ u w : ℝ × ℝ, det3 u w w = 0 := fun u w => by simp only [det3_eq]; ring
  -- candidates differ from `q`, and a point is not both a `p` and an `r`
  have hpq : ∀ p, (realOracle P).validP s q p = true → p ≠ q := fun p hp e => by
    simp only [Oracle.validP, realOracle, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [e, z] at hp; exact lt_irrefl _ hp.2
  have hrq : ∀ r, (realOracle P).validR s q r = true → r ≠ q := fun r hr e => by
    simp only [Oracle.validR, realOracle, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [e, z] at hr; exact lt_irrefl _ hr.2
  have hpr : ∀ p r, (realOracle P).validP s q p = true → (realOracle P).validR s q r = true →
      p ≠ r := fun p r hp hr e => by
    simp only [Oracle.validP, Oracle.validR, realOracle, Bool.and_eq_true, decide_eq_true_eq]
      at hp hr
    subst e
    have := det3_swap23 (P s) (P p) (P q)
    linarith [hp.2, hr.2]
  have e1 : ∀ a b, det2 (P q - P a) (P q - P b) = det3 (P q) (P a) (P b) := fun a b => by
    simp only [det2, det3_eq, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : ∀ a b, det2 (P q - P a) (P b - P q) = det3 (P a) (P q) (P b) := fun a b => by
    simp only [det2, det3_eq, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : ∀ a b, det2 (P a - P q) (P q - P b) = det3 (P a) (P q) (P b) := fun a b => by
    simp only [det2, det3_eq, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : ∀ a b, det2 (P a - P q) (P b - P q) = det3 (P q) (P a) (P b) := fun a b => by
    simp only [det2, det3_eq, Prod.fst_sub, Prod.snd_sub]
  rcases mem_around.1 hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases mem_around.1 hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;> simp only [dir]
  · rw [e1]; exact hnd _ _ _ (hpq a ha).symm (hpq b hb).symm fun e => hxy (e ▸ rfl)
  · rw [e2]; exact hnd _ _ _ (hpq a ha) (hpr a b ha hb) (hrq b hb).symm
  · rw [e3]; exact hnd _ _ _ (hrq a ha) (hpr b a hb ha).symm (hpq b hb).symm
  · rw [e4]; exact hnd _ _ _ (hrq a ha).symm (hrq b hb).symm fun e => hxy (e ▸ rfl)

/-- The candidates around `q` are sorted by direction, without repetitions. -/
theorem around_sorted (hP : Nondegenerate P) (s q : Fin n) :
    ((realOracle P).around s q).Pairwise (fun x y => 0 < det2 (dir P q x) (dir P q y)) ∧
      ((realOracle P).around s q).Nodup := by
  set B := ((List.finRange n).filter ((realOracle P).validP s q)).map Sum.inl ++
    ((List.finRange n).filter ((realOracle P).validR s q)).map Sum.inr with hB
  set le := fun x y => (realOracle P).before q x y || decide (x = y)
  have hA : (realOracle P).around s q = B.mergeSort le := rfl
  have hmemB : ∀ x, x ∈ B ↔ x ∈ (realOracle P).around s q := fun x => by
    rw [hA, List.mem_mergeSort]
  have hnodup : ((realOracle P).around s q).Nodup := by
    rw [hA, (List.mergeSort_perm B le).nodup_iff, hB]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · exact ((List.nodup_finRange n).filter _).map Sum.inl_injective
    · exact ((List.nodup_finRange n).filter _).map Sum.inr_injective
    · simp
  refine ⟨?_, hnodup⟩
  have hle : (B.mergeSort le).Pairwise (fun x y => le x y) := by
    have e : B.mergeSort le = (B.attach.mergeSort fun a b => le a.1 b.1).map Subtype.val := by
      rw [List.map_mergeSort (s := le) (f := Subtype.val) (fun _ _ _ _ => rfl),
        List.attach_map_subtype_val]
    rw [e, List.pairwise_map]
    refine List.pairwise_mergeSort (fun a b c hab hbc => ?_) (fun a b => ?_) _
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq, before_iff] at hab hbc ⊢
      rcases hab with hab | hab
      · rcases hbc with hbc | hbc
        · by_cases hac : a.1 = c.1
          · exact Or.inr hac
          · exact Or.inl (det2_trans (dir_half ((hmemB _).1 a.2)) (dir_half ((hmemB _).1 b.2))
              (dir_half ((hmemB _).1 c.2)) hab hbc)
        · exact hbc ▸ Or.inl hab
      · exact hab ▸ hbc
    · simp only [le, Bool.or_eq_true, decide_eq_true_eq, before_iff]
      by_cases hab : a.1 = b.1
      · simp [hab]
      · have := det2_ne_zero hP ((hmemB _).1 a.2) ((hmemB _).1 b.2) hab
        rcases this.lt_or_gt with h | h
        · right; left; rw [det2_antisymm]; linarith
        · simp [h]
  rw [hA] at hnodup ⊢
  refine (hle.and hnodup).imp fun {x y} ⟨h, hxy⟩ => ?_
  simp only [le, Bool.or_eq_true, decide_eq_true_eq, before_iff] at h
  exact h.resolve_right hxy

/-- The sweep around `q` gives, for a valid first edge `p q`, the sum of `w r` over all `r` that
may follow `p q`. -/
theorem colOf_sweep (hP : Nondegenerate P) {s p q : Fin n}
    (hf : (realOracle P).first s p q = true) (w : Fin n → ℕ) :
    (Oracle.colOf (Oracle.sweep w ((realOracle P).around s q)).1).getD p 0 =
      ∑ r, if (realOracle P).next s p q r then w r else 0 := by
  classical
  obtain ⟨hsorted, hnodup⟩ := around_sorted hP s q
  obtain ⟨hp, hq, hpq⟩ := realOracle_first.1 hf
  have hpmem : Sum.inl p ∈ (realOracle P).around s q :=
    mem_around.2 (Or.inl ⟨p, by simp [Oracle.validP, realOracle, hp, hpq], rfl⟩)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hpmem
  have hkeys : ((Oracle.sweep w ((realOracle P).around s q)).1.map Prod.fst).Nodup := by
    rw [Oracle.sweep_fst_keys]
    exact hnodup.filterMap fun a a' b ha ha' => by
      rcases a with a | a <;> rcases a' with a' | a' <;> simp_all
  rw [Oracle.colOf_getD _ hkeys ((Oracle.mem_sweep_fst w).2 ⟨l₁, l₂, hl, rfl⟩)]
  rw [hl] at hsorted hnodup
  have hnd₂ : l₂.Nodup := (List.nodup_cons.1 (List.nodup_append.1 hnodup).2.1).2
  rw [Oracle.sumR_eq w hnd₂]
  refine sum_congr rfl fun r _ => ?_
  rw [List.pairwise_append, List.pairwise_cons] at hsorted
  congr 1
  apply propext
  constructor
  · intro hr
    have hrmem : Sum.inr r ∈ (realOracle P).around s q := by rw [hl]; simp [hr]
    obtain ⟨r', hr', e⟩ := (mem_around.1 hrmem).resolve_left (by rintro ⟨_, _, h⟩; simp at h)
    obtain rfl : r = r' := Sum.inr_injective e
    have h1 := hsorted.2.1.1 _ hr
    rw [← before_iff] at h1
    simp only [Oracle.validR, realOracle, Bool.and_eq_true, decide_eq_true_eq] at hr'
    simp only [Oracle.before, realOracle, decide_eq_true_eq] at h1
    exact realOracle_next.2 ⟨hr'.1, h1, hr'.2⟩
  · intro hn
    obtain ⟨hr1, hr2, hr3⟩ := realOracle_next.1 hn
    have hrmem : Sum.inr r ∈ (realOracle P).around s q :=
      mem_around.2 (Or.inr ⟨r, by simp [Oracle.validR, realOracle, hr1, hr3], rfl⟩)
    rw [hl] at hrmem
    rcases List.mem_append.1 hrmem with h | h
    · exfalso
      have h1 := hsorted.2.2 _ h _ (List.mem_cons_self ..)
      have h2 : 0 < det2 (dir P q (.inl p)) (dir P q (.inr r)) := by
        rw [← before_iff]; simp [Oracle.before, realOracle, hr2]
      rw [det2_antisymm] at h1; linarith
    · rcases List.mem_cons.1 h with h | h
      · simp at h
      · exact h

theorem getD_ofFn {α : Type*} (f : Fin n → α) (q : Fin n) (d : α) :
    (Array.ofFn f).getD q d = f q := by
  simp [Array.getD_eq_getD_getElem?]

theorem get_ofFn_ofFn' (f : Fin n → Array ℕ) (q p : Fin n) :
    Oracle.get (Array.ofFn f) q p = (f q).getD p 0 := by
  simp [Oracle.get, Array.getD_eq_getD_getElem?]

theorem get_incTable (hP : Nondegenerate P) (s : Fin n) (m : ℕ) : ∀ p q,
    (realOracle P).first s p q = true →
      Oracle.get (Oracle.incTable (Array.ofFn ((realOracle P).around s)) m) q p =
        (realOracle P).g s m p q := by
  induction m with
  | zero => intro p q _; simp [Oracle.incTable, Oracle.get_tab, Oracle.g]
  | succ m ih =>
    intro p q hf
    rw [Oracle.incTable, Oracle.incStep, get_ofFn_ofFn', getD_ofFn, colOf_sweep hP hf, Oracle.g]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with hn
    · obtain ⟨hp, hq, -⟩ := realOracle_first.1 hf
      obtain ⟨hr, -, hqr⟩ := realOracle_next.1 hn
      exact ih q r (realOracle_first.2 ⟨hq, hr, hqr⟩)
    · rfl

theorem get_incTableEmpty (hP : Nondegenerate P) (s : Fin n) (m : ℕ) : ∀ p q,
    (realOracle P).first s p q = true →
      Oracle.get (Oracle.incTableEmpty (Array.ofFn ((realOracle P).around s))
        ((realOracle P).emptyTab s) m) q p = (realOracle P).gEmpty s m p q := by
  induction m with
  | zero => intro p q _; simp [Oracle.incTableEmpty, Oracle.emptyTab, Oracle.get_tab, Oracle.gEmpty]
  | succ m ih =>
    intro p q hf
    rw [Oracle.incTableEmpty, Oracle.incStepEmpty, get_ofFn_ofFn', getD_ofFn, getD_ofFn,
      colOf_sweep hP hf, Oracle.gEmpty, Oracle.get_emptyTab]
    have e : ∀ r, (if (realOracle P).next s p q r = true then
        Oracle.get (Oracle.incTableEmpty (Array.ofFn ((realOracle P).around s))
          ((realOracle P).emptyTab s) m) r q else 0) =
        (if (realOracle P).next s p q r = true then (realOracle P).gEmpty s m q r else 0) :=
      fun r => by
        split_ifs with hn
        · obtain ⟨hp, hq, -⟩ := realOracle_first.1 hf
          obtain ⟨hr, -, hqr⟩ := realOracle_next.1 hn
          exact ih q r (realOracle_first.2 ⟨hq, hr, hqr⟩)
        · rfl
    simp only [e]
    split_ifs <;> simp

/-- The incremental evaluation computes `count`. -/
theorem countInc_eq (hP : Nondegenerate P) (k : ℕ) :
    (realOracle P).countInc k = (realOracle P).count k := by
  refine sum_congr rfl fun s _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split_ifs with hf
  · exact get_incTable hP s (k - 3) p q hf
  · rfl

/-- The incremental evaluation computes `countEmpty`. -/
theorem countEmptyInc_eq (hP : Nondegenerate P) (k : ℕ) :
    (realOracle P).countEmptyInc k = (realOracle P).countEmpty k := by
  refine sum_congr rfl fun s _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split_ifs with hf
  · exact get_incTableEmpty hP s (k - 3) p q hf
  · rfl

end ConvexCount
