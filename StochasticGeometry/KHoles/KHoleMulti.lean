/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.KHole
import KHoles.AnnulusBasic

/-!
# The proposition on k-holes near a hole, for several disks

The remark after the proposition on k-holes near a hole in the follow-up paper on holes in random
point sets (in preparation): for `K = C \ (U₁ ∪ ⋯ ∪ U_J)` as in part (b) of the theorem on
non-convex regions (open disks with pairwise disjoint closures), if `∂Uᵢ` meets `int C` for some
`i`, then `EH_k(n) ≥ c n^{k/2}` for every `k ≥ 3`.

Proof: a localisation of the one-disk proof (`KHole.lean`). Put
`C' = C \ ⋃_{j ≠ i} Uⱼ`, so that `C' \ Uᵢ = K` (`diff_eucBall_eq_diff_iUnion`). A point `p` of
`∂Uᵢ ∩ int C` lies outside the closed disks `Ūⱼ`, `j ≠ i` (`lt_sqDist_of_disjoint`), so it lies in
the interior of `C'` (`mem_interior_diff_biUnion`). The one-disk proof only uses the circle
through a point of the interior and the measurability of `K`, not the convexity or compactness of
`C`; it is restated in this generality as `exists_EH_ge_khole_of_measurable` and applied to `C'`
and `Uᵢ`. In the paper's words: the arc of `∂Uᵢ` used in the proof is chosen at positive distance
from the other disks, the regions `Q_j` lie in `K`, and `area (P ∩ K) ≤ area (P \ Uᵢ)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace KHoles

/-- The proof of `exists_EH_ge_khole` for an arbitrary set `C` with `C \ U` measurable. -/
theorem exists_EH_ge_khole_of_measurable {C : Set (ℝ × ℝ)} {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hKm : MeasurableSet (C \ eucBall z r)) (hK1 : volume (C \ eucBall z r) = 1)
    (hmeet : ∃ p ∈ interior C, sqDist 1 p z = r ^ 2) {k : ℕ} (hk : 3 ≤ k) :
    ∃ c > 0, ∀ n ≥ k, ENNReal.ofReal (c * (n : ℝ) ^ ((k : ℝ) / 2)) ≤ EH (C \ eucBall z r) n k := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨h, hh, c₂, hc₂, δ₀, hδ₀, hQ⟩ := exists_arcRegions hr hmeet hk1
  set δs := min δ₀ (min 1 (1 / (2 * c₂ + 2))) with hδsdef
  have hδs : 0 < δs := by positivity
  have hδsc : δs ≤ 1 / (2 * c₂ + 2) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : c₂ * δs ^ 2 ≤ 1 / 2 := by
    have hδs1 : δs ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hδsc
    nlinarith [mul_nonneg hc₂ hδs.le]
  refine ⟨(δs * h / k) ^ k / (2 * k.factorial), by positivity, fun n hn => ?_⟩
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (show 1 ≤ n by omega))
  set δ := δs / √(n : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  have hδle : δ ≤ δs := div_le_self hδs.le hs1
  obtain ⟨Q, hQm, hQK, hQvol, hQq⟩ := hQ δ hδ (hδle.trans (min_le_left _ _))
  have hx1 : c₂ * δ ^ 2 ≤ 1 := by
    have : c₂ * δ ^ 2 ≤ c₂ * δs ^ 2 := by gcongr
    linarith
  have hbox := emptyProbIn_ge_box (N := n - k) hQm hQK
    (b := ENNReal.ofReal ((1 - c₂ * δ ^ 2) ^ (n - k))) fun q hq => by
      obtain ⟨hci, harea⟩ := hQq q hq
      refine ⟨hci, ?_⟩
      rw [ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_one]
      gcongr
  rw [EH_eq_choose_mul_in hKm hK1]
  calc ENNReal.ofReal ((δs * h / k) ^ k / (2 * k.factorial) * (n : ℝ) ^ ((k : ℝ) / 2))
        ≤ ENNReal.ofReal (n.choose k * (δ * h) ^ k * (1 - c₂ * δ ^ 2) ^ (n - k)) :=
          ENNReal.ofReal_le_ofReal (real_bound_khole hk1 hn hh hc₂ hδs hsmall)
    _ = n.choose k * ((∏ j, volume (Q j)) * ENNReal.ofReal ((1 - c₂ * δ ^ 2) ^ (n - k))) := by
          simp only [hQvol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity), mul_assoc]
    _ ≤ n.choose k * emptyProbIn (C \ eucBall z r) k (n - k) := by gcongr

/-- A point on the circle `|p - a| = s` lies outside the closed disk `|p - b| ≤ t` if
`(s + t)² < |a - b|²` (`s, t > 0`). -/
lemma lt_sqDist_of_disjoint {a b p : ℝ × ℝ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hab : (s + t) ^ 2 < sqDist 1 a b) (hp : sqDist 1 p a = s ^ 2) : t ^ 2 < sqDist 1 p b := by
  by_contra hle
  rw [not_lt] at hle
  -- `u = p - a`, `v = p - b`, `a - b = v - u`
  set u1 := p.1 - a.1
  set u2 := p.2 - a.2
  set v1 := p.1 - b.1
  set v2 := p.2 - b.2
  have hu : u1 ^ 2 + u2 ^ 2 = s ^ 2 := by simpa [sqDist] using hp
  have hv : v1 ^ 2 + v2 ^ 2 ≤ t ^ 2 := by simpa [sqDist] using hle
  have hd : sqDist 1 a b = (v1 - u1) ^ 2 + (v2 - u2) ^ 2 := by
    simp only [sqDist, u1, u2, v1, v2]; ring
  -- Cauchy-Schwarz: `(u · v)² ≤ |u|² |v|² ≤ (s t)²`
  have hcs : (u1 * v1 + u2 * v2) ^ 2 ≤ (s * t) ^ 2 := by
    have h0 : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [sq_nonneg (u1 * v2 - u2 * v1), mul_le_mul_of_nonneg_left hv h0]
  have hdot : -(s * t) ≤ u1 * v1 + u2 * v2 := (abs_le_of_sq_le_sq' hcs (by positivity)).1
  rw [hd] at hab
  nlinarith

/-- A point of `int C` outside the closed disks `Ūⱼ`, `j ≠ i`, lies in the interior of
`C \ ⋃_{j ≠ i} Uⱼ`. -/
lemma mem_interior_diff_biUnion {J : ℕ} {C : Set (ℝ × ℝ)} (z : Fin J → ℝ × ℝ) (r : Fin J → ℝ)
    (i : Fin J) {p : ℝ × ℝ} (hpC : p ∈ interior C)
    (hp : ∀ j ∈ ({i}ᶜ : Set (Fin J)), r j ^ 2 < sqDist 1 p (z j)) :
    p ∈ interior (C \ ⋃ j ∈ ({i}ᶜ : Set (Fin J)), eucBall (z j) (r j)) := by
  set W := ⋂ j ∈ ({i}ᶜ : Set (Fin J)), {q : ℝ × ℝ | r j ^ 2 < sqDist 1 q (z j)}
  have hW : IsOpen W :=
    (Set.toFinite _).isOpen_biInter fun j _ =>
      isOpen_lt continuous_const (by unfold sqDist; fun_prop)
  have hsub : interior C ∩ W ⊆ C \ ⋃ j ∈ ({i}ᶜ : Set (Fin J)), eucBall (z j) (r j) := by
    rintro q ⟨hqC, hqW⟩
    refine ⟨interior_subset hqC, ?_⟩
    simp only [mem_iUnion, not_exists, mem_eucBall, not_lt]
    intro j hj
    exact (mem_iInter₂.1 hqW j hj).le
  exact interior_maximal hsub (isOpen_interior.inter hW) ⟨hpC, mem_iInter₂.2 hp⟩

/-- `(C \ ⋃_{j ≠ i} Uⱼ) \ Uᵢ = C \ ⋃ⱼ Uⱼ`. -/
lemma diff_eucBall_eq_diff_iUnion {J : ℕ} (C : Set (ℝ × ℝ)) (z : Fin J → ℝ × ℝ) (r : Fin J → ℝ)
    (i : Fin J) :
    (C \ ⋃ j ∈ ({i}ᶜ : Set (Fin J)), eucBall (z j) (r j)) \ eucBall (z i) (r i) =
      C \ ⋃ j, eucBall (z j) (r j) := by
  ext p
  simp only [Set.mem_sdiff, mem_iUnion, mem_compl_iff, mem_singleton_iff, not_exists]
  constructor
  · rintro ⟨⟨hC, h⟩, hi⟩
    refine ⟨hC, fun j hj => ?_⟩
    by_cases hji : j = i
    · exact hi (hji ▸ hj)
    · exact h j hji hj
  · rintro ⟨hC, h⟩
    exact ⟨⟨hC, fun j _ => h j⟩, h i⟩

/-- The proposition on k-holes near a hole, for several disks: for a convex body `C` and open disks
`Uⱼ = eucBall (z j) (r j)` with pairwise disjoint closures and `area (C \ ⋃ⱼ Uⱼ) = 1`, if the
circle `∂Uᵢ` meets the interior of `C` for some `i`, then `EH_k(n) ≥ c n^{k/2}` for all `k ≥ 3`
and `n ≥ k`. Convexity of `C` is not needed (`_hC` is unused). -/
theorem exists_EH_ge_khole_multi {C : Set (ℝ × ℝ)} (_hC : Convex ℝ C) (hCc : IsCompact C)
    {J : ℕ} (z : Fin J → ℝ × ℝ) (r : Fin J → ℝ) (hr : ∀ i, 0 < r i)
    (hdisj : ∀ i j, i ≠ j → (r i + r j) ^ 2 < sqDist 1 (z i) (z j))
    (hK1 : volume (C \ ⋃ j, eucBall (z j) (r j)) = 1)
    (hmeet : ∃ i, ∃ p ∈ interior C, sqDist 1 p (z i) = r i ^ 2) {k : ℕ} (hk : 3 ≤ k) :
    ∃ c > 0, ∀ n ≥ k,
      ENNReal.ofReal (c * (n : ℝ) ^ ((k : ℝ) / 2)) ≤ EH (C \ ⋃ j, eucBall (z j) (r j)) n k := by
  obtain ⟨i, p, hpC, hpi⟩ := hmeet
  set C' := C \ ⋃ j ∈ ({i}ᶜ : Set (Fin J)), eucBall (z j) (r j) with hC'
  have hK : C' \ eucBall (z i) (r i) = C \ ⋃ j, eucBall (z j) (r j) :=
    diff_eucBall_eq_diff_iUnion C z r i
  have hKm : MeasurableSet (C' \ eucBall (z i) (r i)) := by
    rw [hK]
    exact hCc.isClosed.measurableSet.diff (MeasurableSet.iUnion fun j => measurableSet_eucBall _ _)
  have hmeet' : ∃ q ∈ interior C', sqDist 1 q (z i) = r i ^ 2 := by
    refine ⟨p, mem_interior_diff_biUnion z r i hpC fun j hj => ?_, hpi⟩
    exact lt_sqDist_of_disjoint (hr i) (hr j) (hdisj i j (Ne.symm hj)) hpi
  rw [← hK] at hK1 ⊢
  exact exists_EH_ge_khole_of_measurable (hr i) hKm hK1 hmeet' hk

end KHoles
