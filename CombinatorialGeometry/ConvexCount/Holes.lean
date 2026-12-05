/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ConvexCount.Fans
import KHoles.HoleDefs

/-!
# Empty convex polygons (Section 4)

A convex polygon with lowest vertex `s` and counterclockwise vertices `s, L[0], L[1], …` is empty
(a hole in the sense of `KHoles.IsHole`) iff all fan triangles `s L[i] L[i+1]` are empty
(`emptyChain_iff_hole`): a point of the convex hull that is not a vertex lies in some fan
triangle (`exists_fan_triangle`, by separating it from the polygon otherwise). Hence
`countEmpty k` is the number of `k`-holes (`countEmpty_eq_holeCount`).
-/

namespace ConvexCount

open OrderTypes ErdosSzekeres Finset

variable {n : ℕ} {P : Fin n → ℝ × ℝ}

theorem realOracle_emptyTri {s a b : Fin n} : (realOracle P).emptyTri s a b = true ↔
    ∀ x, x ≠ s → x ≠ a → x ≠ b → ¬ (0 < det3 (P s) (P a) (P x) ∧ 0 < det3 (P a) (P b) (P x) ∧
      0 < det3 (P b) (P s) (P x)) := by
  simp [Oracle.emptyTri, realOracle]

/-- A point strictly to the right of a line that has all points of `T` weakly to its left is not
in the convex hull of `T`. -/
theorem notMem_convexHull_of_left {T : Finset (Fin n)} {u w z : ℝ × ℝ}
    (hT : ∀ t ∈ T, 0 ≤ det3 u w (P t)) (hz : det3 u w z < 0) :
    z ∉ convexHull ℝ (P '' (T : Set (Fin n))) := fun h => by
  have := convexHull_min (by rintro _ ⟨t, ht, rfl⟩; exact hT t ht) (convex_left u w) h
  exact absurd this (by simpa using hz)

/-- A point of the convex hull of a fan polygon that is not a vertex lies strictly inside one of
the fan triangles `s L[i] L[i+1]`. -/
theorem exists_fan_triangle (hP : Nondegenerate P) {s : Fin n} {m : ℕ} {L : List (Fin n)}
    (hL : L ∈ (realOracle P).fans s m) {j : Fin n} (hj : j ∉ insert s L.toFinset)
    (hx : P j ∈ convexHull ℝ (P '' ((insert s L.toFinset : Finset (Fin n)) : Set (Fin n)))) :
    ∃ i, ∃ h : i + 1 < L.length, 0 < det3 (P s) (P L[i]) (P j) ∧
      0 < det3 (P L[i]) (P L[i + 1]) (P j) ∧ 0 < det3 (P L[i + 1]) (P s) (P j) := by
  classical
  obtain ⟨hlen, habove, hpw, htri⟩ := fan_props hL
  have hang := List.pairwise_iff_getElem.1 hpw
  have hnd : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → det3 (P a) (P b) (P c) ≠ 0 :=
    fun a b c hab hac hbc h => hP a b c hab hac hbc (by simp [orient, h])
  have hjs : j ≠ s := fun h => hj (h ▸ mem_insert_self _ _)
  have hjL : ∀ l (h : l < L.length), L[l] ≠ j := fun l h e =>
    hj (mem_insert_of_mem (List.mem_toFinset.2 (e ▸ List.getElem_mem h)))
  have hLs : ∀ l (h : l < L.length), L[l] ≠ s := fun l h e =>
    lt_irrefl (key (P s)) (by simpa [e] using habove _ (List.getElem_mem h))
  have hσ : ∀ l (h : l < L.length), det3 (P s) (P L[l]) (P j) ≠ 0 := fun l h =>
    hnd _ _ _ (hLs l h).symm hjs.symm (hjL l h)
  -- the points of the polygon
  have hpts : ∀ (Q : ℝ × ℝ → Prop), Q (P s) → (∀ l (h : l < L.length), Q (P L[l])) →
      ∀ t ∈ insert s L.toFinset, Q (P t) := by
    intro Q h0 h1 t ht
    rcases mem_insert.1 ht with rfl | ht
    · exact h0
    · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 ht)
      exact h1 l hl
  have z1 : ∀ u w : ℝ × ℝ, det3 u w u = 0 := fun u w => by simp only [det3_eq]; ring
  have z2 : ∀ u w : ℝ × ℝ, det3 u w w = 0 := fun u w => by simp only [det3_eq]; ring
  -- `j` is to the left of `s L[0]`
  have h0 : (0 : ℝ) < det3 (P s) (P L[0]) (P j) := by
    rcases (hσ 0 (by omega)).lt_or_gt with hlt | hgt
    · exfalso
      refine notMem_convexHull_of_left (u := P s) (w := P L[0])
        (hpts (fun z => (0 : ℝ) ≤ det3 (P s) (P L[0]) z) (z1 _ _).ge fun l hl => ?_) hlt hx
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · exact (z2 _ _).ge
      · exact (hang 0 l (by omega) hl hl0).le
    · exact hgt
  -- `j` is to the right of `s L[last]`
  have hlast : det3 (P s) (P L[m + 1]) (P j) < 0 := by
    have e : ∀ z, det3 (P L[m + 1]) (P s) z = -det3 (P s) (P L[m + 1]) z := fun z => by
      simp only [det3_eq]; ring
    rcases (hσ (m + 1) (by omega)).lt_or_gt with hlt | hgt
    · exact hlt
    · exfalso
      refine notMem_convexHull_of_left (u := P L[m + 1]) (w := P s)
        (hpts (fun z => (0 : ℝ) ≤ det3 (P L[m + 1]) (P s) z) (by rw [e, z1]; simp)
          fun l hl => ?_) (by rw [e]; linarith) hx
      show (0 : ℝ) ≤ det3 (P L[m + 1]) (P s) (P L[l])
      rw [e]
      rcases Nat.lt_or_ge l (m + 1) with hl1 | hl1
      · have := hang l (m + 1) hl (by omega) hl1
        have := det3_swap23 (P s) (P L[l]) (P L[m + 1])
        linarith
      · obtain rfl : l = m + 1 := by omega
        rw [z2]; simp
  -- the first sign change
  have ivt : ∀ d i (hi : i < L.length), L.length = i + 1 + d →
      0 < det3 (P s) (P L[i]) (P j) → ∃ l, ∃ hl : l + 1 < L.length,
        0 < det3 (P s) (P L[l]) (P j) ∧ det3 (P s) (P L[l + 1]) (P j) < 0 := by
    intro d
    induction d with
    | zero =>
      intro i hi hd hpos
      obtain rfl : i = m + 1 := by omega
      linarith
    | succ d ih =>
      intro i hi hd hpos
      rcases (hσ (i + 1) (by omega)).lt_or_gt with h | h
      · exact ⟨i, by omega, hpos, h⟩
      · exact ih (i + 1) (by omega) (by omega) h
  obtain ⟨i, hi, hpos, hneg⟩ := ivt (m + 1) 0 (by omega) (by omega) h0
  have hii : L[i] ≠ L[i + 1] := fun e => by
    have := hang i (i + 1) (by omega) hi (by omega)
    rw [e, z2] at this; exact lt_irrefl _ this
  rcases (hnd _ _ _ hii (hjL i (by omega)) (hjL (i + 1) hi)).lt_or_gt with h | h
  · exfalso
    refine notMem_convexHull_of_left (u := P L[i]) (w := P L[i + 1])
      (hpts (fun z => (0 : ℝ) ≤ det3 (P L[i]) (P L[i + 1]) z) ?_ fun l hl => ?_) h hx
    · have := hang i (i + 1) (by omega) hi (by omega)
      have e : det3 (P L[i]) (P L[i + 1]) (P s) = det3 (P s) (P L[i]) (P L[i + 1]) := by
        simp only [det3_eq]; ring
      rw [e]; exact this.le
    · rcases lt_trichotomy l i with hl1 | rfl | hl1
      · have := htri l i (i + 1) hl1 (by omega) hi
        have e : det3 (P L[i]) (P L[i + 1]) (P L[l]) = det3 (P L[l]) (P L[i]) (P L[i + 1]) := by
          simp only [det3_eq]; ring
        rw [e]; exact this.le
      · exact (z1 _ _).ge
      · rcases Nat.lt_or_ge (i + 1) l with hl2 | hl2
        · exact (htri i (i + 1) l (by omega) hl2 hl).le
        · obtain rfl : l = i + 1 := by omega
          exact (z2 _ _).ge
  · refine ⟨i, hi, hpos, h, ?_⟩
    have e : det3 (P L[i + 1]) (P s) (P j) = -det3 (P s) (P L[i + 1]) (P j) := by
      simp only [det3_eq]; ring
    rw [e]; linarith

/-- A fan polygon is empty iff all its fan triangles are empty. -/
theorem emptyChain_iff_hole (hP : Nondegenerate P) {s : Fin n} {m : ℕ} {L : List (Fin n)}
    (hL : L ∈ (realOracle P).fans s m) : (realOracle P).emptyChain s L = true ↔
      ∀ j, j ∉ insert s L.toFinset →
        P j ∉ convexHull ℝ (P '' ((insert s L.toFinset : Finset (Fin n)) : Set (Fin n))) := by
  rw [(realOracle P).emptyChain_iff]
  constructor
  · intro hE j hj hx
    obtain ⟨i, hi, h1, h2, h3⟩ := exists_fan_triangle hP hL hj hx
    refine realOracle_emptyTri.1 (hE i hi) j (fun h => hj (h ▸ mem_insert_self _ _))
      (fun h => hj ?_) (fun h => hj ?_) ⟨h1, h2, h3⟩ <;>
      exact mem_insert_of_mem (List.mem_toFinset.2 (h ▸ List.getElem_mem _))
  · intro hH i hi
    obtain ⟨-, -, hpw, -⟩ := fan_props hL
    have hD := List.pairwise_iff_getElem.1 hpw i (i + 1) (by omega) hi (by omega)
    refine realOracle_emptyTri.2 fun x hxs hxa hxb ⟨h1, h2, h3⟩ => ?_
    have htri : InTriangle (P s) (P L[i]) (P L[i + 1]) (P x) :=
      ⟨mul_pos hD h1, mul_pos hD h2, mul_pos hD h3⟩
    have hsT : s ∈ insert s L.toFinset := mem_insert_self _ _
    have haT : L[i] ∈ insert s L.toFinset :=
      mem_insert_of_mem (List.mem_toFinset.2 (List.getElem_mem _))
    have hbT : L[i + 1] ∈ insert s L.toFinset :=
      mem_insert_of_mem (List.mem_toFinset.2 (List.getElem_mem _))
    by_cases hx : x ∈ insert s L.toFinset
    · exact not_inTriangle_of_convexIndependent (convexIndependent_of_fan hL)
        (i := ⟨s, hsT⟩) (j := ⟨_, haT⟩) (k := ⟨_, hbT⟩) (m := ⟨x, hx⟩)
        (fun h => hxs (congrArg Subtype.val h)) (fun h => hxa (congrArg Subtype.val h))
        (fun h => hxb (congrArg Subtype.val h)) htri
    · refine hH x hx (convexHull_mono ?_ (mem_convexHull_of_inTriangle htri))
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨s, hsT, rfl⟩
      · exact ⟨_, haT, rfl⟩
      · exact ⟨_, hbT, rfl⟩

open Classical in
/-- For each lowest vertex `s`, the empty fans are in bijection with the `(m + 3)`-holes with
lowest vertex `s`. -/
theorem card_fans_empty (hP : Nondegenerate P) (s : Fin n) (m : ℕ) :
    (((realOracle P).fans s m).filter fun L => (realOracle P).emptyChain s L = true).card =
      (univ.filter fun T : Finset (Fin n) => KHoles.IsHole (m + 3) P T ∧ IsLowest P s T).card := by
  refine card_bij (fun L _ => insert s L.toFinset) (fun L hL => ?_)
    (fun L₁ h₁ L₂ h₂ h => fan_inj (mem_filter.1 h₁).1 (mem_filter.1 h₂).1 h) (fun T hT => ?_)
  · obtain ⟨hL, hE⟩ := mem_filter.1 hL
    obtain ⟨hc, hci, hlow⟩ := fan_spec hL
    simpa using ⟨⟨hc, hci, (emptyChain_iff_hole hP hL).1 hE⟩, hlow⟩
  · simp only [mem_filter, mem_univ, true_and] at hT
    obtain ⟨⟨hc, hci, hH⟩, hlow⟩ := hT
    obtain ⟨L, hL, rfl⟩ := exists_fan hP hc hci hlow
    exact ⟨L, mem_filter.2 ⟨hL, (emptyChain_iff_hole hP hL).2 hH⟩, rfl⟩

/-- **Correctness of the algorithm for empty polygons** (Mitchell–Rote–Sundaram–Woeginger,
Section 4): for points in general position and `3 ≤ k`, `countEmpty k` is the number of
`k`-holes. -/
theorem countEmpty_eq_holeCount (hP : Nondegenerate P) {k : ℕ} (hk : 3 ≤ k) :
    (realOracle P).countEmpty k = KHoles.holeCount k P := by
  classical
  rw [(realOracle P).countEmpty_eq, KHoles.holeCount]
  refine Eq.trans ?_ (card_eq_sum_lowest (KHoles.IsHole k P) fun T hT =>
    ⟨by rw [hT.1]; exact hk, hT.2.1⟩).symm
  refine sum_congr rfl fun s _ => ?_
  rw [card_fans_empty hP]
  congr 1; ext T
  simp only [mem_filter, mem_univ, true_and, show k - 3 + 3 = k by omega]

end ConvexCount
