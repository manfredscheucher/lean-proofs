/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ProjectiveES.Chart
import ConvexCount.Fans

/-!
# Each projective gon is counted once per vertex

For a projective gon `(G, N)` and a vertex `s`, the *successor* `t` of `s` (`IsSucc`) is the
vertex such that all other vertices lie to the left of `s → t` (after the reorientation `N`). It
exists and is unique (`exists_isSucc`, `isSucc_unique`): the relation `ψ(s, a, b) = +` is a
strict total order on `G \ {s}`, since a cyclic triple `a, b, c` would put `s` into the projective
triangle `a b c`.

Consequently (`sum_edgeSets`): summing, over all ordered pairs `s ≠ t` and both signs `τ`, the
number of `k`-sets `G ∋ s, t` that form a gon (or hole) in the edge chart `chartN χ s t τ` gives
`k` times the number of projective `k`-gons (`k`-holes): each gon is found once for each vertex
`s`, with `t` its successor and `τ` the sign of `t` relative to `s`.

The counted property `Φ` is a parameter (`Admissible`): `IsPGon` and `IsPHole`.
-/

namespace ProjectiveES

open OrderTypes Finset

variable {n : ℕ} {χ : Chirotope n}

theorem signType_eq_zero_of_eq_neg {x : SignType} (h : x = -x) : x = 0 := by
  cases x <;> first | rfl | exact absurd h (by decide)

theorem Uniform.eq_zero_23 (hχ : Uniform χ) (a b : Fin n) : χ a b b = 0 :=
  signType_eq_zero_of_eq_neg (hχ.swap a b b)

theorem Uniform.eq_zero_12 (hχ : Uniform χ) (a b : Fin n) : χ a a b = 0 := by
  refine signType_eq_zero_of_eq_neg ?_
  calc χ a a b = χ a b a := (hχ.rot a a b).symm
    _ = -χ a a b := hχ.swap a a b

theorem Uniform.eq_zero_13 (hχ : Uniform χ) (a b : Fin n) : χ a b a = 0 := by
  rw [hχ.rot a a b, hχ.eq_zero_12]

theorem mem_iff_sg {N : Finset (Fin n)} {x : Fin n} : x ∈ N ↔ sg N x = -1 := by
  unfold sg; split_ifs with h <;> simp [h]

/-! ### The successor of a vertex -/

/-- `t` follows `s` on the projective polygon `(G, N)`: all other vertices lie to the left of
`s → t`. -/
def IsSucc (χ : Chirotope n) (G N : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ G ∧ t ≠ s ∧ ∀ i ∈ G, i ≠ s → i ≠ t → reorient χ N s t i = 1

theorem isSucc_unique (hχ : Uniform χ) {G N : Finset (Fin n)} {s t t' : Fin n}
    (h : IsSucc χ G N s t) (h' : IsSucc χ G N s t') : t = t' := by
  by_contra hne
  have e1 := h.2.2 t' h'.1 h'.2.1 (Ne.symm hne)
  have e2 := h'.2.2 t h.1 h.2.1 hne
  have := (hχ.reorient N).swap s t t'
  rw [e1, e2] at this
  exact absurd this (by decide)

theorem exists_succ_aux {ψ : Chirotope n} (hψ : Uniform ψ) {G : Finset (Fin n)}
    (hG : ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ∀ d ∈ G, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
      ¬ InPTri ψ a b c d) {s : Fin n} (hs : s ∈ G) (h2 : ∃ t ∈ G, t ≠ s) :
    ∃ t ∈ G, t ≠ s ∧ ∀ i ∈ G, i ≠ s → i ≠ t → ψ s t i = 1 := by
  have hne : (G.erase s).Nonempty := by
    obtain ⟨t, ht, hts⟩ := h2; exact ⟨t, mem_erase.2 ⟨hts, ht⟩⟩
  have hdist : ∀ a b, ψ s a b = 1 → a ≠ b := fun a b h hab => by
    rw [hab, hψ.eq_zero_23] at h; exact absurd h (by decide)
  have hflip : ∀ a b, ψ s a b ≠ 1 → ψ s a b ≠ 0 → ψ s b a = 1 := fun a b h1 h0 => by
    rw [hψ.swap s a b]
    generalize ψ s a b = x at h1 h0
    cases x
    · exact absurd rfl h0
    · rfl
    · exact absurd rfl h1
  obtain ⟨m, hm, hmin⟩ := ConvexCount.exists_min_of_total (fun a b => ψ s a b = 1) (G.erase s)
    hne
    (fun a ha b hb hab => by
      by_cases h : ψ s a b = 1
      · exact Or.inl h
      · exact Or.inr (hflip a b h
          (hψ.ne_zero s a b (ne_of_mem_erase ha).symm (ne_of_mem_erase hb).symm hab)))
    (fun a ha b hb c hc hab hbc => by
      by_contra hac
      have hab' := hdist a b hab
      have hbc' := hdist b c hbc
      have hac' : a ≠ c := by
        rintro rfl
        have := hψ.swap s a b
        rw [hab, hbc] at this
        exact absurd this (by decide)
      have hca := hflip a c hac
        (hψ.ne_zero s a c (ne_of_mem_erase ha).symm (ne_of_mem_erase hc).symm hac')
      refine hG a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) s hs
        hab' hac' hbc' (ne_of_mem_erase ha).symm (ne_of_mem_erase hb).symm
        (ne_of_mem_erase hc).symm ?_
      refine ⟨?_, ?_⟩
      · rw [hψ.rot s a b, hψ.rot s b c, hab, hbc]
      · rw [hψ.rot s b c, hψ.rot s c a, hbc, hca])
  exact ⟨m, mem_of_mem_erase hm, ne_of_mem_erase hm,
    fun i hi his him => hmin i (mem_erase.2 ⟨his, hi⟩) him⟩

theorem exists_isSucc (hχ : Uniform χ) {G N : Finset (Fin n)} (hG : IsPGon χ G N) {s : Fin n}
    (hs : s ∈ G) (h2 : ∃ t ∈ G, t ≠ s) : ∃ t, IsSucc χ G N s t := by
  obtain ⟨t, ht, hts, h⟩ := exists_succ_aux (hχ.reorient N) hG hs h2
  exact ⟨t, ht, hts, h⟩

theorem reorient_inter {G N : Finset (Fin n)} {a b c : Fin n} (ha : a ∈ G) (hb : b ∈ G)
    (hc : c ∈ G) : reorient χ (N ∩ G) a b c = reorient χ N a b c := by
  rw [reorient_congr (e := 1) (e' := 1) rfl (sg_inter ha) (sg_inter hb) (sg_inter hc), one_mul]

/-- The successor only depends on the signs of the vertices. -/
theorem isSucc_inter_iff {G N : Finset (Fin n)} {s t : Fin n} (hs : s ∈ G) :
    IsSucc χ G (N ∩ G) s t ↔ IsSucc χ G N s t := by
  unfold IsSucc
  constructor
  · rintro ⟨ht, hts, h⟩
    exact ⟨ht, hts, fun i hi his hit => by rw [← reorient_inter hs ht hi]; exact h i hi his hit⟩
  · rintro ⟨ht, hts, h⟩
    exact ⟨ht, hts, fun i hi his hit => by rw [reorient_inter hs ht hi]; exact h i hi his hit⟩

/-! ### Counting -/

/-- The properties counted by the algorithm: they imply `IsPGon` and depend only on the signs of
the vertices up to a global sign. -/
structure Admissible (χ : Chirotope n) (Φ : Finset (Fin n) → Finset (Fin n) → Prop) : Prop where
  gon : ∀ G N, Φ G N → IsPGon χ G N
  congr : ∀ G N N' (e : SignType), e * e = 1 → (∀ x ∈ G, sg N' x = e * sg N x) →
    (Φ G N' ↔ Φ G N)

theorem admissible_isPGon (χ : Chirotope n) : Admissible χ (IsPGon χ) :=
  ⟨fun _ _ h => h, fun _ _ _ _ he h => isPGon_congr he h⟩

theorem admissible_isPHole (χ : Chirotope n) : Admissible χ (IsPHole χ) :=
  ⟨fun _ _ h => h.1, fun _ _ _ _ he h => isPHole_congr he h⟩

variable (χ) (Φ : Finset (Fin n) → Finset (Fin n) → Prop) [∀ G N, Decidable (Φ G N)]

/-- The `k`-sets containing `s, t` with property `Φ` in the edge chart `(s, t, τ)`. -/
def edgeSets (k : ℕ) (s t : Fin n) (τ : Bool) : Finset (Finset (Fin n)) :=
  univ.filter fun G => G.card = k ∧ s ∈ G ∧ t ∈ G ∧ Φ G (chartN χ s t τ)

/-- The polygons with property `Φ` containing `s`, represented with `s` not negated. -/
def atSet (k : ℕ) (s : Fin n) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun GN => GN.1.card = k ∧ s ∈ GN.1 ∧ GN.2 ⊆ GN.1 ∧ s ∉ GN.2 ∧ Φ GN.1 GN.2

/-- The polygons with property `Φ`, normalized representatives. -/
def normSet (k : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter fun GN => GN.1.card = k ∧ Normal GN.1 GN.2 ∧ Φ GN.1 GN.2

theorem normal_iff {G N : Finset (Fin n)} (hN : N ⊆ G) (hG : G.Nonempty) :
    Normal G N ↔ G.min' hG ∉ N := by
  constructor
  · rintro ⟨-, h⟩ hm
    obtain ⟨b, hb, hlt⟩ := h _ hm
    exact absurd (G.min'_le b hb) (not_le.2 hlt)
  · intro hm
    refine ⟨hN, fun a ha => ⟨G.min' hG, G.min'_mem hG, lt_of_le_of_ne (G.min'_le a (hN ha))
      fun e => hm (e ▸ ha)⟩⟩

theorem normal_sdiff_iff {G N : Finset (Fin n)} (hN : N ⊆ G) (hG : G.Nonempty) :
    Normal G (G \ N) ↔ ¬ Normal G N := by
  rw [normal_iff sdiff_subset hG, normal_iff hN hG, mem_sdiff, not_and, not_not]
  exact ⟨fun h => h (G.min'_mem hG), fun h _ => h⟩

variable {χ Φ}

theorem signType_eq_of_mul {b y z : SignType} (h : 1 * b * y * z = 1) : y = b * z := by
  revert h; revert b y z; decide

/-- In the edge chart of a vertex `s` (not negated) and its successor `t`, the vertices of the
polygon get their signs in `N`. -/
theorem sg_chartN_of_isSucc (hχ : Uniform χ) {G N : Finset (Fin n)} {s t : Fin n} (hsN : s ∉ N)
    (ht : IsSucc χ G N s t) :
    ∀ x ∈ G, sg (chartN χ s t (decide (t ∈ N))) x = 1 * sg N x := by
  have hsgs : sg N s = 1 := by simp [sg, hsN]
  intro x hx
  rw [one_mul]
  by_cases hxs : x = s
  · rw [hxs, sg_chartN_s, hsgs]
  by_cases hxt : x = t
  · rw [hxt, sg_chartN_t χ (Ne.symm ht.2.1)]
    unfold bsg sg; by_cases htN : t ∈ N <;> simp [htN]
  have h0 := hχ.ne_zero s t x (Ne.symm ht.2.1) (Ne.symm hxs) (Ne.symm hxt)
  rw [sg_chartN _ hxs hxt h0]
  have e := ht.2.2 x hx hxs hxt
  have hbt : sg N t = bsg (decide (t ∈ N)) := by
    unfold bsg sg; by_cases htN : t ∈ N <;> simp [htN]
  simp only [reorient, hsgs, hbt] at e
  exact (signType_eq_of_mul e).symm

/-- Summing over the second vertex `t` and the sign `τ` gives the polygons containing `s`. -/
theorem sum_edgeSets_eq (hχ : Uniform χ) (hΦ : Admissible χ Φ) {k : ℕ} (hk : 2 ≤ k)
    (s : Fin n) :
    ∑ t, (if s = t then 0 else
      (edgeSets χ Φ k s t false).card + (edgeSets χ Φ k s t true).card) =
      (atSet Φ k s).card := by
  classical
  set D := (univ : Finset (Fin n × Bool × Finset (Fin n))).filter
    fun x => x.1 ≠ s ∧ x.2.2 ∈ edgeSets χ Φ k s x.1 x.2.1
  have hD : D.card = ∑ t, (if s = t then 0 else
      (edgeSets χ Φ k s t false).card + (edgeSets χ Φ k s t true).card) := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases hts : s = t
    · simp [hts]
    · simp only [if_neg hts, Ne.symm hts, ne_eq, not_false_eq_true, true_and]
      rw [← card_filter, ← card_filter, filter_mem_eq_inter, filter_mem_eq_inter, univ_inter,
        univ_inter, add_comm]
  rw [← hD]
  have hsucc : ∀ t τ G, t ≠ s → s ∈ G → t ∈ G → IsSucc χ G (chartN χ s t τ ∩ G) s t :=
    fun t τ G hts hs ht => (isSucc_inter_iff hs).2
      ⟨ht, hts, fun i _ his hit => reorient_chartN hχ (Ne.symm hts) τ his hit⟩
  refine card_nbij (fun x => (x.2.2, chartN χ s x.1 x.2.1 ∩ x.2.2)) ?_ ?_ ?_
  · rintro ⟨t, τ, G⟩ hx
    simp only [D, edgeSets, atSet, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨hts, hG, hs, ht, hP⟩ := hx
    refine ⟨hG, hs, inter_subset_right, fun h => ?_,
      (hΦ.congr G _ _ 1 rfl fun x hx => sg_inter hx).2 hP⟩
    simp [chartN] at h
  · rintro ⟨t, τ, G⟩ hx ⟨t', τ', G'⟩ hx' he
    simp only [D, edgeSets, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at hx hx'
    obtain ⟨hts, -, hs, ht, -⟩ := hx
    obtain ⟨hts', -, -, ht', -⟩ := hx'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hN⟩ := he
    have h1 := hsucc t τ G hts hs ht
    have h2 := hsucc t' τ' G hts' hs ht'
    rw [← hN] at h2
    obtain rfl := isSucc_unique hχ h1 h2
    have : t ∈ chartN χ s t τ ∩ G ↔ t ∈ chartN χ s t τ' ∩ G := by rw [hN]
    simp only [mem_inter, chartN, mem_filter, mem_univ, true_and, ht, hts, ne_eq,
      not_false_eq_true, if_true, and_true] at this
    simp only [Prod.mk.injEq, true_and, and_true]
    cases τ <;> cases τ' <;> simp_all
  · rintro ⟨G, N⟩ hGN
    simp only [atSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hGN
    obtain ⟨hG, hs, hNG, hsN, hP⟩ := hGN
    obtain ⟨t0, ht0, ht0s⟩ := exists_mem_ne (by omega : 1 < G.card) s
    obtain ⟨t, ht⟩ := exists_isSucc hχ (hΦ.gon G N hP) hs ⟨t0, ht0, ht0s⟩
    have hsg := sg_chartN_of_isSucc hχ hsN ht
    have hNeq : chartN χ s t (decide (t ∈ N)) ∩ G = N := by
      ext x
      by_cases hx : x ∈ G
      · rw [mem_inter, mem_iff_sg, mem_iff_sg (N := N) (x := x), hsg x hx, one_mul]
        simp [hx]
      · simp only [mem_inter, hx, and_false, false_iff]
        exact fun h => hx (hNG h)
    refine ⟨(t, decide (t ∈ N), G), ?_, by simp only [hNeq]⟩
    simp only [D, edgeSets, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨ht.2.1, hG, hs, ht.1, (hΦ.congr G _ _ 1 rfl hsg).2 hP⟩

/-- The polygons containing `s` with `s` not negated correspond to the normalized ones
containing `s` (by the global sign flip). -/
theorem card_atSet (hΦ : Admissible χ Φ) (k : ℕ) (s : Fin n) :
    (atSet Φ k s).card = ((normSet Φ k).filter fun GN => s ∈ GN.1).card := by
  refine card_nbij' (fun GN => (GN.1, if Normal GN.1 GN.2 then GN.2 else GN.1 \ GN.2))
    (fun GN => (GN.1, if s ∈ GN.2 then GN.1 \ GN.2 else GN.2)) ?_ ?_ ?_ ?_
  · rintro ⟨G, N⟩ h
    simp only [atSet, normSet, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at h ⊢
    obtain ⟨hG, hs, hNG, hsN, hP⟩ := h
    split_ifs with hn
    · exact ⟨⟨hG, hn, hP⟩, hs⟩
    · exact ⟨⟨hG, (normal_sdiff_iff hNG ⟨s, hs⟩).2 hn,
        (hΦ.congr G _ _ (-1) rfl fun x hx => sg_sdiff hx).2 hP⟩, hs⟩
  · rintro ⟨G, N⟩ h
    simp only [atSet, normSet, coe_filter, mem_filter, mem_univ, true_and,
      Set.mem_ofPred_eq] at h ⊢
    obtain ⟨⟨hG, hn, hP⟩, hs⟩ := h
    split_ifs with hsN
    · exact ⟨hG, hs, sdiff_subset, fun h => (mem_sdiff.1 h).2 hsN,
        (hΦ.congr G _ _ (-1) rfl fun x hx => sg_sdiff hx).2 hP⟩
    · exact ⟨hG, hs, hn.1, hsN, hP⟩
  · rintro ⟨G, N⟩ h
    simp only [atSet, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨-, hs, hNG, hsN, -⟩ := h
    by_cases hn : Normal G N
    · simp [hn, hsN]
    · have : s ∈ G \ N := mem_sdiff.2 ⟨hs, hsN⟩
      simp [hn, this, Finset.sdiff_sdiff_eq_self hNG]
  · rintro ⟨G, N⟩ h
    simp only [normSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    obtain ⟨⟨-, hn, -⟩, hs⟩ := h
    by_cases hsN : s ∈ N
    · have : ¬ Normal G (G \ N) := fun h => (normal_sdiff_iff hn.1 ⟨s, hs⟩).1 h hn
      simp [hsN, this, Finset.sdiff_sdiff_eq_self hn.1]
    · simp [hsN, hn]

/-- **Each polygon is counted `k` times**: the sum over all edge charts of the number of
`k`-sets with property `Φ` containing the edge is `k` times the number of polygons. -/
theorem sum_edgeSets (hχ : Uniform χ) (hΦ : Admissible χ Φ) {k : ℕ} (hk : 2 ≤ k) :
    ∑ s, ∑ t, (if s = t then 0 else
      (edgeSets χ Φ k s t false).card + (edgeSets χ Φ k s t true).card) =
      k * (normSet Φ k).card := by
  simp only [sum_edgeSets_eq hχ hΦ hk, card_atSet hΦ, card_filter]
  rw [sum_comm]
  calc ∑ GN ∈ normSet Φ k, ∑ s, (if s ∈ GN.1 then 1 else 0)
      = ∑ GN ∈ normSet Φ k, k := by
        refine sum_congr rfl fun GN hGN => ?_
        rw [← card_filter, filter_mem_eq_inter, univ_inter]
        exact (mem_filter.1 hGN).2.1
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

end ProjectiveES
