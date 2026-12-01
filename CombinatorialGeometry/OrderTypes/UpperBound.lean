/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import OrderTypes.Basic
import OrderTypes.Warren
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Upper bound on the number of order types (Goodman–Pollack, via Warren)

The number of non-degenerate order types of `n` points is at most `(4 e n²)^{2n} = n^{4n+o(n)}`
(J. E. Goodman, R. Pollack, *Upper bounds for configurations and polytopes in ℝ^d*, Discrete
Comput. Geom. 1 (1986); cf. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, and
arXiv:2007.15334, Section 1). The proof applies Warren's bound `OrderTypes.warren_bound`
(statement only, proof `sorry`) to the `n³` polynomials `det3` in the `2n` coordinates: a
chirotope is constant on each connected component of the set of non-degenerate configurations.

Main results: `card_realizableNondeg_le` (`Nat.card (realizableNondeg n) ≤ (4 e n²)^{2n}`) and
`upper_bound` (the grid count is at most `n^{4n + f n}` with `f = o(n)`).
-/

open MvPolynomial Filter Asymptotics

namespace OrderTypes

variable {n : ℕ}

/-- The configuration with `x`-coordinates `x 0, …, x (n-1)` and `y`-coordinates
`x n, …, x (2n-1)`. -/
def toConfig (x : Fin (n + n) → ℝ) : Fin n → ℝ × ℝ :=
  fun i => (x (Fin.castAdd n i), x (Fin.natAdd n i))

/-- Inverse of `toConfig`. -/
def fromConfig (P : Fin n → ℝ × ℝ) : Fin (n + n) → ℝ :=
  Fin.append (fun i => (P i).1) (fun i => (P i).2)

theorem toConfig_fromConfig (P : Fin n → ℝ × ℝ) : toConfig (fromConfig P) = P := by
  funext i
  simp only [toConfig, fromConfig]
  rw [Fin.append_left, Fin.append_right]

/-- The polynomial `det3` of the points `a, b, c` in the `2n` coordinates. -/
noncomputable def detPoly (a b c : Fin n) : MvPolynomial (Fin (n + n)) ℝ :=
  (X (Fin.castAdd n b) - X (Fin.castAdd n a)) * (X (Fin.natAdd n c) - X (Fin.natAdd n a)) -
    (X (Fin.natAdd n b) - X (Fin.natAdd n a)) * (X (Fin.castAdd n c) - X (Fin.castAdd n a))

theorem eval_detPoly (x : Fin (n + n) → ℝ) (a b c : Fin n) :
    eval x (detPoly a b c) = det3 (toConfig x a) (toConfig x b) (toConfig x c) := by
  simp [detPoly, det3_eq, toConfig]

theorem totalDegree_detPoly (a b c : Fin n) : (detPoly a b c).totalDegree ≤ 2 := by
  have h1 : ∀ i j : Fin (n + n), (X i - X j : MvPolynomial (Fin (n + n)) ℝ).totalDegree ≤ 1 :=
    fun i j => (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  have h2 : ∀ i j k l : Fin (n + n),
      ((X i - X j) * (X k - X l) : MvPolynomial (Fin (n + n)) ℝ).totalDegree ≤ 2 := by
    intro i j k l
    have := h1 i j
    have := h1 k l
    exact (totalDegree_mul _ _).trans (by omega)
  exact (totalDegree_sub _ _).trans (max_le (h2 _ _ _ _) (h2 _ _ _ _))

/-- Triples of pairwise distinct labels. -/
def Distinct3 (t : Fin n × Fin n × Fin n) : Prop := t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

open Classical in
/-- `detPoly` on pairwise distinct triples, the constant `1` otherwise. -/
noncomputable def polyOf (t : Fin n × Fin n × Fin n) : MvPolynomial (Fin (n + n)) ℝ :=
  if Distinct3 t then detPoly t.1 t.2.1 t.2.2 else 1

/-- The `n³` polynomials `polyOf`, indexed by `Fin (n³)`. -/
noncomputable def polys (n : ℕ) (i : Fin (Fintype.card (Fin n × Fin n × Fin n))) :
    MvPolynomial (Fin (n + n)) ℝ :=
  polyOf ((Fintype.equivFin _).symm i)

/-- The common non-vanishing set of `polys n`. -/
def nondegSet (n : ℕ) : Set (Fin (n + n) → ℝ) := {x | ∀ i, eval x (polys n i) ≠ 0}

theorem mem_nondegSet_iff (x : Fin (n + n) → ℝ) :
    x ∈ nondegSet n ↔ Nondegenerate (toConfig x) := by
  constructor
  · intro hx a b c hab hac hbc
    have := hx (Fintype.equivFin _ (a, b, c))
    rw [polys, Equiv.symm_apply_apply, polyOf, if_pos ⟨hab, hac, hbc⟩, eval_detPoly] at this
    rwa [Ne, orient_eq_zero_iff]
  · intro hP i
    rw [polys, polyOf]
    split_ifs with h
    · rw [eval_detPoly]
      exact fun h0 => hP _ _ _ h.1 h.2.1 h.2.2 ((orient_eq_zero_iff _ _ _).2 h0)
    · simp

theorem det3_self_left (p q : ℝ × ℝ) : det3 p p q = 0 := by rw [det3_eq]; ring
theorem det3_self_right (p q : ℝ × ℝ) : det3 p q q = 0 := by rw [det3_eq]; ring
theorem det3_self_mid (p q : ℝ × ℝ) : det3 p q p = 0 := by rw [det3_eq]; ring

/-- The chirotope is constant on the connected components of `nondegSet n`. -/
theorem chirotope_eq_of_component {x y : nondegSet n}
    (h : (x : ConnectedComponents (nondegSet n)) = y) :
    chirotope (toConfig x.1) = chirotope (toConfig y.1) := by
  rw [ConnectedComponents.coe_eq_coe'] at h
  funext a b c
  simp only [chirotope, orient]
  by_cases hd : Distinct3 (a, b, c)
  · set f : nondegSet n → ℝ := fun z => det3 (toConfig z.1 a) (toConfig z.1 b) (toConfig z.1 c)
    have hf : Continuous f := by
      have : f = fun z : nondegSet n => eval z.1 (detPoly a b c) := by
        funext z; rw [eval_detPoly]
      rw [this]; exact (continuous_eval _).comp continuous_subtype_val
    have hne : ∀ z : nondegSet n, f z ≠ 0 := by
      intro z
      have := (mem_nondegSet_iff z.1).1 z.2 a b c hd.1 hd.2.1 hd.2.2
      rwa [Ne, orient_eq_zero_iff] at this
    have hpc := (isPreconnected_connectedComponent (x := y))
    have hy : y ∈ connectedComponent y := mem_connectedComponent
    have ivt1 := hpc.intermediate_value h hy hf.continuousOn
    have ivt2 := hpc.intermediate_value hy h hf.continuousOn
    change SignType.sign (f x) = SignType.sign (f y)
    rcases lt_or_gt_of_ne (hne x) with hx | hx <;> rcases lt_or_gt_of_ne (hne y) with hy' | hy'
    · rw [sign_neg hx, sign_neg hy']
    · obtain ⟨z, -, hz⟩ := ivt1 ⟨hx.le, hy'.le⟩; exact absurd hz (hne z)
    · obtain ⟨z, -, hz⟩ := ivt2 ⟨hy'.le, hx.le⟩; exact absurd hz (hne z)
    · rw [sign_pos hx, sign_pos hy']
  · simp only [Distinct3, not_and_or, not_not] at hd
    rcases hd with h1 | h1 | h1 <;> subst h1 <;>
      simp [det3_self_left, det3_self_right, det3_self_mid]

/-- **Goodman–Pollack bound** (from Warren's bound): there are at most `(4 e n²)^{2n}`
non-degenerate order types of `n ≥ 2` points. -/
theorem card_realizableNondeg_le (hn : 2 ≤ n) :
    Finite (realizableNondeg n) ∧
      (Nat.card (realizableNondeg n) : ℝ) ≤ (4 * Real.exp 1 * n ^ 2) ^ (2 * n) := by
  have hcard : Fintype.card (Fin n × Fin n × Fin n) = n ^ 3 := by simp; ring
  have hW := warren_bound (d := n + n) (m := Fintype.card (Fin n × Fin n × Fin n)) (D := 2)
    (by omega) (by rw [hcard]; nlinarith [Nat.mul_le_mul hn hn]) (by norm_num) (polys n)
    (by
      intro i; rw [polys, polyOf]
      split_ifs
      · exact totalDegree_detPoly _ _ _
      · simp)
  have hW' : Finite (ConnectedComponents (nondegSet n)) ∧
      (Nat.card (ConnectedComponents (nondegSet n)) : ℝ) ≤
        (4 * Real.exp 1 * (2 : ℕ) * (Fintype.card (Fin n × Fin n × Fin n) : ℕ) / (n + n : ℕ)) ^
          (n + n) := hW
  obtain ⟨hfin, hle⟩ := hW'
  -- an injection from the order types into the connected components
  have hchoice : ∀ χ : realizableNondeg n, ∃ z : nondegSet n, chirotope (toConfig z.1) = χ.1 := by
    rintro ⟨χ, P, hP, rfl⟩
    refine ⟨⟨fromConfig P, ?_⟩, by simp [toConfig_fromConfig]⟩
    rw [mem_nondegSet_iff, toConfig_fromConfig]; exact hP
  choose g hg using hchoice
  let G : realizableNondeg n → ConnectedComponents (nondegSet n) := fun χ => (g χ : _)
  have hG : Function.Injective G := by
    intro χ χ' h
    apply Subtype.ext
    rw [← hg χ, ← hg χ']
    exact chirotope_eq_of_component h
  have hfin' : Finite (realizableNondeg n) := Finite.of_injective G hG
  refine ⟨hfin', ?_⟩
  have h1 : Nat.card (realizableNondeg n) ≤ Nat.card (ConnectedComponents (nondegSet n)) :=
    Nat.card_le_card_of_injective G hG
  refine (Nat.cast_le.2 h1).trans (hle.trans (le_of_eq ?_))
  rw [hcard]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show (n : ℝ) + n = 2 * n by ring, show n + n = 2 * n by ring]
  congr 1
  field_simp

/-- The error term `f n = 2 n log(4e) / log n`, so that `(4 e n²)^{2n} = n^{4n + f n}`. -/
noncomputable def upperErr (n : ℕ) : ℝ := 2 * n * Real.log (4 * Real.exp 1) / Real.log n

theorem upperErr_isLittleO : upperErr =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : (fun n : ℕ => 2 * Real.log (4 * Real.exp 1) / Real.log n) =o[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    exact tendsto_const_nhds.div_atTop hlog
  have := h0.mul_isBigO (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  simp only [one_mul] at this
  refine this.congr_left (fun n => ?_)
  simp only [upperErr]; ring

theorem pow_upper_eq (hn : 2 ≤ n) :
    (4 * Real.exp 1 * n ^ 2) ^ (2 * n) = (n : ℝ) ^ ((4 * n : ℝ) + upperErr n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog : Real.log n ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact (Real.log_pos this).ne'
  rw [Real.rpow_add hn0, Real.rpow_def_of_pos hn0 (upperErr n), upperErr,
    show Real.log n * (2 * n * Real.log (4 * Real.exp 1) / Real.log n) =
      (2 * n : ℕ) * Real.log (4 * Real.exp 1) by field_simp; push_cast; ring,
    ← Real.log_rpow (by positivity), Real.exp_log (by positivity), Real.rpow_natCast,
    show (4 * n : ℝ) = ((4 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    mul_pow, show 4 * n = 2 * (2 * n) by ring, pow_mul]
  ring

/-- The upper bound of Theorem 1 of arXiv:2007.15334 (Goodman–Pollack): at most `n^{4n+o(n)}`
non-degenerate order types, in particular on the grid. -/
theorem upper_bound (N : ℕ) (hn : 2 ≤ n) :
    ((gridOrderTypes n N).card : ℝ) ≤ (n : ℝ) ^ ((4 * n : ℝ) + upperErr n) := by
  obtain ⟨hfin, hle⟩ := card_realizableNondeg_le hn
  rw [← pow_upper_eq hn]
  refine le_trans ?_ hle
  have hsub := gridOrderTypes_subset n N
  have : (gridOrderTypes n N).card = Nat.card (↑(gridOrderTypes n N) : Set (Chirotope n)) := by
    simp
  rw [this]
  exact_mod_cast Nat.card_mono (Set.finite_coe_iff.mp hfin) hsub

end OrderTypes
