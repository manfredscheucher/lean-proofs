/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Bridge
import ErdosSzekeres.Points
import ErdosSzekeres.LowerBound

/-!
# Projective k-gons and k-holes: executable counting and first bounds

* `intChi P`, `vecChi V`: computable chirotopes of integer points of `ℝ²` and of integer vectors
  (points of `ℝP²` in homogeneous coordinates); `projCount_int`, `projCountEmpty_int`,
  `projCount_vec`, `projCountEmpty_vec`: the algorithm counts their projective `k`-gons and
  `k`-holes. Examples with `#eval`.
* `card_pgons_three`: every sign class on three points is a projective triangle; for points in
  general position these are four distinct triangles (`ppoly_inj`), fact (i) below
  Definition 1.
* `exists_six_no_five_hole`: a set of 6 points of `ℝ²` in general position without projective
  5-holes (Proposition 4: `h₅ᵖ(6) = 0`), certified by running the algorithm (`decide`).
* `exists_pgon`: every set of more than `C(2k-4, k-2)` points in general position contains `k`
  points of `ℝ²` in projective convex position (from `ES(k) ≤ C(2k-4, k-2) + 1`, Section 2).
* `exists_no_pgon`: there are `2^(⌈k/2⌉-2)` points in general position with no `k` points in
  projective convex position (`ESᵖ(k) > 2^(⌈k/2⌉-2)`, Section 2), since the two chains of a
  projective gon are in convex position.
-/

namespace ProjectiveES

open OrderTypes Finset ErdosSzekeres

variable {n : ℕ}

/-! ### Computable chirotopes -/

/-- The sign of an integer (computable). -/
def zsign (x : ℤ) : SignType := if 0 < x then 1 else if x < 0 then -1 else 0

theorem zsign_eq (x : ℤ) : zsign x = SignType.sign x := by rw [sign_apply]; rfl

/-- The chirotope of integer points of the plane. -/
def intChi (P : Fin n → ℤ × ℤ) : Chirotope n := fun a b c => zsign (detZ (P a) (P b) (P c))

theorem intChi_eq (P : Fin n → ℤ × ℤ) : intChi P = vchi (vec ∘ castZ ∘ P) := by
  rw [vchi_vec]
  funext a b c
  simp only [intChi, chirotope, Function.comp, orient_castZ, zsign_eq]

/-- The determinant of three integer vectors. -/
def vdetZ (u v w : Fin 3 → ℤ) : ℤ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The chirotope of integer vectors (points of `ℝP²` in homogeneous coordinates). -/
def vecChi (V : Fin n → Fin 3 → ℤ) : Chirotope n := fun a b c => zsign (vdetZ (V a) (V b) (V c))

/-- The integer vectors as real vectors. -/
def castV (V : Fin n → Fin 3 → ℤ) : Fin n → Fin 3 → ℝ := fun i j => (V i j : ℝ)

theorem vecChi_eq (V : Fin n → Fin 3 → ℤ) : vecChi V = vchi (castV V) := by
  funext a b c
  have e : vdet (castV V a) (castV V b) (castV V c) = (vdetZ (V a) (V b) (V c) : ℝ) := by
    simp only [vdet, vdetZ, castV]; push_cast; ring
  simp only [vecChi, vchi, e, zsign_eq, sign_intCast]

/-- The algorithm counts the projective `k`-gons of integer points in general position. -/
theorem projCount_int {P : Fin n → ℤ × ℤ} (hP : Nondegenerate (castZ ∘ P)) {k : ℕ}
    (hk : 3 ≤ k) : projCount (intChi P) k = (pgons (intChi P) k).card := by
  rw [intChi_eq]; exact projCount_eq ((genPos_vec_iff _).2 hP) hk

/-- The algorithm counts the projective `k`-holes of integer points in general position. -/
theorem projCountEmpty_int {P : Fin n → ℤ × ℤ} (hP : Nondegenerate (castZ ∘ P)) {k : ℕ}
    (hk : 3 ≤ k) : projCountEmpty (intChi P) k = (pholes (intChi P) k).card := by
  rw [intChi_eq]; exact projCountEmpty_eq ((genPos_vec_iff _).2 hP) hk

/-- The algorithm counts the projective `k`-gons of integer vectors in general position. -/
theorem projCount_vec {V : Fin n → Fin 3 → ℤ} (hV : GenPos (castV V)) {k : ℕ} (hk : 3 ≤ k) :
    projCount (vecChi V) k = (pgons (vecChi V) k).card := by
  rw [vecChi_eq]; exact projCount_eq hV hk

/-- The algorithm counts the projective `k`-holes of integer vectors in general position. -/
theorem projCountEmpty_vec {V : Fin n → Fin 3 → ℤ} (hV : GenPos (castV V)) {k : ℕ}
    (hk : 3 ≤ k) : projCountEmpty (vecChi V) k = (pholes (vecChi V) k).card := by
  rw [vecChi_eq]; exact projCountEmpty_eq hV hk

/-! ### Examples -/

/-- A convex pentagon with one point inside (the inner pentagon of the diagonals). -/
def pentagon : Fin 6 → ℤ × ℤ := ![(0, 0), (4, 0), (5, 3), (2, 5), (-1, 3), (2, 2)]

/-- Eight points (the example of `ConvexCount.Main`). -/
def eight : Fin 8 → ℤ × ℤ := ![(0, 0), (7, 1), (10, 5), (5, 11), (1, 7), (4, 3), (3, 6), (6, 5)]

/-- Six points of `ℝP²` in homogeneous coordinates, two of them at infinity (`(0, x, y)`). -/
def sixProj : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![1, 4, 1], ![1, 1, 4], ![2, 7, 9], ![0, 1, 0], ![0, 1, 3]]

/-- info: ([80, 45, 6, 0], [40, 15, 0, 0]) -/
#guard_msgs in
#eval ((List.range' 3 4).map (projCount (intChi pentagon)),
  (List.range' 3 4).map (projCountEmpty (intChi pentagon)))

/-- info: ([224, 210, 56, 4, 0, 0], [92, 51, 8, 0, 0, 0]) -/
#guard_msgs in
#eval ((List.range' 3 6).map (projCountInc (intChi eight)),
  (List.range' 3 6).map (projCountEmptyInc (intChi eight)))

/-- info: ([80, 45, 6, 0], [44, 23, 4, 0]) -/
#guard_msgs in
#eval ((List.range' 3 4).map (projCount (vecChi sixProj)),
  (List.range' 3 4).map (projCountEmpty (vecChi sixProj)))

theorem nondegenerate_pentagon : Nondegenerate (castZ ∘ pentagon) := by
  intro a b c hab hac hbc
  simp only [Function.comp, orient_castZ, ne_eq, sign_eq_zero_iff]
  revert a b c
  decide

/-- **Proposition 4, `h₅ᵖ(6) = 0`**: six points in general position without a projective
5-hole (certified by the algorithm). -/
theorem exists_six_no_five_hole :
    ∃ P : Fin 6 → ℝ × ℝ, Nondegenerate P ∧ pholes (chirotope P) 5 = ∅ := by
  refine ⟨castZ ∘ pentagon, nondegenerate_pentagon, card_eq_zero.1 ?_⟩
  have e : chirotope (castZ ∘ pentagon) = intChi pentagon := by
    rw [intChi_eq, vchi_vec]
  rw [e, ← projCountEmpty_int nondegenerate_pentagon (by norm_num)]
  decide

/-! ### Projective triangles -/

theorem normal_iff_subset_erase {G N : Finset (Fin n)} (hG : G.Nonempty) :
    Normal G N ↔ N ⊆ G.erase (G.min' hG) := by
  constructor
  · intro h x hx
    exact mem_erase.2 ⟨fun e => (normal_iff h.1 hG).1 h (e ▸ hx), h.1 hx⟩
  · intro h
    have hNG : N ⊆ G := h.trans (erase_subset _ _)
    exact (normal_iff hNG hG).2 fun hm => (notMem_erase _ _) (h hm)

/-- A nonempty set has `2^(|G|-1)` sign classes. -/
theorem card_normal {G : Finset (Fin n)} (hG : G.Nonempty) :
    (univ.filter fun N => Normal G N).card = 2 ^ (G.card - 1) := by
  rw [← card_erase_of_mem (G.min'_mem hG), ← card_powerset]
  congr 1
  ext N
  simp [normal_iff_subset_erase hG]

/-- **Fact (i) below Definition 1**: every sign class on three points is a projective triangle,
so there are `4 C(n, 3)` of them (for any chirotope; in general position they are distinct
subsets of `ℝP²` by `ppoly_inj`). -/
theorem card_pgons_three (χ : Chirotope n) : (pgons χ 3).card = 4 * n.choose 3 := by
  have hgon : ∀ G N : Finset (Fin n), G.card = 3 → IsPGon χ G N := by
    intro G N hG a ha b hb c hc d hd hab hac hbc hda hdb hdc
    exfalso
    have : ({a, b, c, d} : Finset (Fin n)) ⊆ G := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_insert_of_notMem (by simp [hab, hac, Ne.symm hda]),
      card_insert_of_notMem (by simp [hbc, Ne.symm hdb]),
      card_insert_of_notMem (by simp [Ne.symm hdc]), card_singleton] at this
    omega
  rw [pgons, card_filter, Fintype.sum_prod_type]
  have e : ∀ G : Finset (Fin n), (∑ N, if G.card = 3 ∧ Normal G N ∧ IsPGon χ G N then 1 else 0)
      = if G.card = 3 then 4 else 0 := fun G => by
    by_cases hG : G.card = 3
    · have hne : G.Nonempty := card_pos.1 (by omega)
      rw [if_pos hG]
      have h4 : (univ.filter fun N => Normal G N).card = 4 := by rw [card_normal hne, hG]; rfl
      rw [← h4, card_filter]
      exact sum_congr rfl fun N _ => by simp [hG, hgon G N hG]
    · simp [hG]
  simp only [e]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, ← powerset_univ, ← powersetCard_eq_filter,
    card_powersetCard, card_univ, Fintype.card_fin]

/-! ### Erdős–Szekeres bounds of Section 2 -/

/-- **`ESᵖ(k) ≤ C(2k-4, k-2) + 1`** (via `ES(k)`, planar point sets): every set of more than
`C(2k-4, k-2)` points of `ℝ²` in general position contains `k` points in projective convex
position (even affine: `N = ∅`). -/
theorem exists_pgon {N k : ℕ} (P : Fin N → ℝ × ℝ) (hP : Nondegenerate P) (hk : 3 ≤ k)
    (hN : (2 * k - 4).choose (k - 2) < N) :
    ∃ G : Finset (Fin N), G.card = k ∧ IsPGon (chirotope P) G ∅ := by
  obtain ⟨g, hg, hc⟩ := erdosSzekeres_points P hP hk hN
  refine ⟨univ.map ⟨g, hg⟩, by simp, ?_⟩
  have e : chirotope P = reorient (chirotope P) ∅ := by funext a b c; simp [reorient, sg]
  rw [isPGon_iff_noInTri hP e]
  intro a ha b hb c hc d hd hda hdb hdc
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at ha hb hc hd
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨d, rfl⟩ := hd
  exact not_inTriangle_of_convexIndependent hc (fun e => hda (congrArg g e))
    (fun e => hdb (congrArg g e)) (fun e => hdc (congrArg g e))

/-- **`ESᵖ(k) > 2^(⌈k/2⌉-2)`**: there are `2^(⌈k/2⌉-2)` points in general position in which
every projective gon has fewer than `k` vertices. A projective `k`-gon has a chain with at least
`⌈k/2⌉` points in convex position; take the Erdős–Szekeres lower-bound construction for
`⌈k/2⌉`. -/
theorem exists_no_pgon {k : ℕ} (hk : 3 ≤ k) :
    ∃ P : Fin (2 ^ ((k + 1) / 2 - 2)) → ℝ × ℝ, Nondegenerate P ∧
      ∀ G N, IsPGon (chirotope P) G N → G.card < k := by
  set m := (k + 1) / 2 with hm
  obtain ⟨P, hP, hno⟩ := erdosSzekeres_lower m (by omega)
  refine ⟨P, hP, fun G N h => ?_⟩
  by_contra hGk
  push Not at hGk
  obtain ⟨h1, h2⟩ := isPGon_chains h
  have hsum := card_sdiff_add_card_inter G N
  -- one chain has at least `m` points
  obtain ⟨A, hA, hAm⟩ : ∃ A, IsPGon (chirotope P) A ∅ ∧ m ≤ A.card := by
    by_cases hc : m ≤ (G \ N).card
    · exact ⟨_, h1, hc⟩
    · exact ⟨_, h2, by omega⟩
  by_cases hm3 : m < 3
  · -- `m = 2`: a single point
    have h1 := card_le_univ A
    simp only [Fintype.card_fin] at h1
    have h2 : 2 ^ (m - 2) = 1 := by rw [show m - 2 = 0 by omega, pow_zero]
    omega
  obtain ⟨T, hTA, hT⟩ := exists_subset_card_eq hAm
  have hci := (isPGon_empty_iff hP (by omega : 3 ≤ T.card)).1 (hA.mono hTA)
  let e : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  refine hno (fun i => (e i : Fin _)) (fun i j hij => e.injective (Subtype.ext hij)) ?_
  exact hci.comp_embedding e.toEmbedding

end ProjectiveES
