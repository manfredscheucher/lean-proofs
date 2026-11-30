/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher

# Distinct compatible pairs for the `n - 2` paths (FROS section 3.2, by Hall's theorem)

FROS = Y. Alves Radtke, S. Felsner, J. Obenaus, S. Roch, M. Scheucher, B. Vogtenhuber, *Flip Graph
Connectivity for Arrangements of Pseudolines and Pseudocircles*, https://arxiv.org/abs/2310.19711.

FROS section 3.2 (proof of Lemma 19 and its refinements in 3.2.1): for the triangles `t₁, …, t_{n-2}`
of `A` and a good set `T` of `k` triangles, choose distinct 2-element subsets `T_i ⊆ T` such that
`{t_i} ∪ T_i` is compatible, and `t_i ∈ T_i` if `t_i ∈ T`. FROS choose the pairs greedily and
count conflicts (and for `n ≥ 34`, `n ≥ 24` refine this with a set `B` of triangles with three
conflicts in `T`). Here the pairs are chosen by **Hall's marriage theorem** instead
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`), in an abstract setting: a symmetric
compatibility relation `comp` in which every element of `F` is incompatible with at most three
others (FROS Lemma 17, `card_conflicts_le`).

`exists_pairs`: if `10 ≤ k` and `2|A| ≤ k(k-4)`, the agents `A ⊆ F` get distinct compatible pairs of
`T`. Hall's condition for a set `Y` of agents, with `Y_T = Y ∩ T` and `Y_R = Y \ T`:
* every agent `a ∈ T` has at least `k - 4` admissible pairs (its star), and a pair lies in at
  most two stars, so the union of the stars of `Y_T` has at least `|Y_T|(k-4)/2` pairs;
* an agent `r ∉ T` is compatible with at least `k - 3 ≥ 7` elements of `T`, which form at least
  `11` compatible pairs;
* if `|Y_R| ≥ 7`, every compatible pair of `T` is admissible for some agent of `Y_R`, and there
  are at least `k(k-4)/2 ≥ |A|` compatible pairs.
-/
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Pca.Great.Sig_Order

open Finset Function

namespace Pca.FlipGraph.PL

variable {β : Type*} [DecidableEq β] (comp : β → β → Prop) [DecidableRel comp]

/-- The compatible 2-subsets of `S`. -/
def compPairs (S : Finset β) : Finset (Finset β) :=
  (S.powersetCard 2).filter (fun Q => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → comp u v)

/-- The compatible 2-subsets of `S` containing `a`. -/
def star (S : Finset β) (a : β) : Finset (Finset β) := (compPairs comp S).filter (a ∈ ·)

variable {comp}

lemma mem_compPairs {S : Finset β} {Q : Finset β} :
    Q ∈ compPairs comp S ↔ Q ∈ S.powersetCard 2 ∧ ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → comp u v :=
  mem_filter

/-- Double counting: each pair lies in at most two stars. -/
lemma card_sigma_le_two (M : Finset β) (G : β → Finset (Finset β))
    (hG : ∀ a ∈ M, ∀ Q ∈ G a, a ∈ Q ∧ Q.card = 2) :
    (M.sigma G).card ≤ 2 * (M.biUnion G).card := by
  refine card_le_mul_card_image_of_maps_to (f := fun x => x.2) (fun x hx => ?_) 2 fun Q hQ => ?_
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    exact mem_biUnion.2 ⟨x.1, h1, h2⟩
  · obtain ⟨a, ha, hQa⟩ := mem_biUnion.1 hQ
    calc ((M.sigma G).filter (fun x => x.2 = Q)).card ≤ Q.card := by
          refine card_le_card_of_injOn (fun x => x.1) (fun x hx => ?_) fun x hx y hy hxy => ?_
          · rw [mem_coe] at hx
            obtain ⟨hx', hxQ⟩ := mem_filter.1 hx
            obtain ⟨h1, h2⟩ := mem_sigma.1 hx'
            rw [← hxQ]
            exact (hG _ h1 _ h2).1
          · rw [mem_coe] at hx hy
            obtain ⟨-, hx2⟩ := mem_filter.1 hx
            obtain ⟨-, hy2⟩ := mem_filter.1 hy
            exact Sigma.ext hxy (heq_of_eq (hx2.trans hy2.symm))
      _ = 2 := (hG a ha Q hQa).2

variable (hsymm : ∀ u v, comp u v → comp v u) {F : Finset β}
  (hconf : ∀ u ∈ F, (F.filter (fun v => v ≠ u ∧ ¬ comp u v)).card ≤ 3)
include hsymm

lemma pair_mem_compPairs {S : Finset β} {u v : β} (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S)
    (hc : comp u v) : {u, v} ∈ compPairs comp S := by
  refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair huv⟩, ?_⟩
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hc
    · exact hsymm _ _ hc
    · exact absurd rfl hxy

include hconf

/-- Every `u ∈ S ⊆ F` has at least `|S| - 4` compatible pairs in `S` containing it. -/
lemma card_star_ge {S : Finset β} (hS : S ⊆ F) {u : β} (hu : u ∈ S) :
    S.card - 4 ≤ (star comp S u).card := by
  have hsplit := card_filter_add_card_filter_not (s := S.erase u) (comp u)
  have hc : ((S.erase u).filter (fun v => ¬ comp u v)).card ≤ 3 := by
    refine le_trans (card_le_card fun v hv => ?_) (hconf u (hS hu))
    obtain ⟨hv, hn⟩ := mem_filter.1 hv
    obtain ⟨hvu, hvS⟩ := mem_erase.1 hv
    exact mem_filter.2 ⟨hS hvS, hvu, hn⟩
  have hinj : ((S.erase u).filter (comp u)).card ≤ (star comp S u).card := by
    refine card_le_card_of_injOn (fun v => {u, v}) (fun v hv => ?_) fun v hv v' hv' h => ?_
    · obtain ⟨hv, hc⟩ := mem_filter.1 hv
      obtain ⟨hvu, hvS⟩ := mem_erase.1 hv
      exact mem_filter.2 ⟨pair_mem_compPairs hsymm (Ne.symm hvu) hu hvS hc, by simp⟩
    · exact Pca.Great.Sig.eq_of_pair_eq_pair h (mem_erase.1 (mem_filter.1 hv).1).1
  rw [card_erase_of_mem hu] at hsplit
  omega

/-- At least `|S|(|S|-4)/2` compatible pairs in `S ⊆ F`. -/
lemma card_compPairs_ge {S : Finset β} (hS : S ⊆ F) :
    S.card * (S.card - 4) ≤ 2 * (compPairs comp S).card := by
  have h1 : S.card * (S.card - 4) ≤ (S.sigma (star comp S)).card := by
    rw [card_sigma]
    calc S.card * (S.card - 4) = ∑ _u ∈ S, (S.card - 4) := by simp [sum_const]
      _ ≤ ∑ u ∈ S, (star comp S u).card :=
        sum_le_sum fun u hu => card_star_ge hsymm hconf hS hu
  have h2 := card_sigma_le_two S (star comp S) fun a _ Q hQ => by
    obtain ⟨hQ, haQ⟩ := mem_filter.1 hQ
    exact ⟨haQ, (mem_powersetCard.1 (mem_filter.1 hQ).1).2⟩
  have h3 : S.biUnion (star comp S) ⊆ compPairs comp S :=
    biUnion_subset.2 fun _ _ => filter_subset _ _
  have := card_le_card h3
  omega

/-- The union of the stars of `M ⊆ T ⊆ F` has at least `|M|(|T|-4)/2` pairs. -/
lemma card_biUnion_star_ge {T M : Finset β} (hT : T ⊆ F) (hM : M ⊆ T) :
    M.card * (T.card - 4) ≤ 2 * (M.biUnion (star comp T)).card := by
  have h1 : M.card * (T.card - 4) ≤ (M.sigma (star comp T)).card := by
    rw [card_sigma]
    calc M.card * (T.card - 4) = ∑ _u ∈ M, (T.card - 4) := by simp [sum_const]
      _ ≤ ∑ u ∈ M, (star comp T u).card :=
        sum_le_sum fun u hu => card_star_ge hsymm hconf hT (hM hu)
  have h2 := card_sigma_le_two M (star comp T) fun a _ Q hQ => by
    obtain ⟨hQ, haQ⟩ := mem_filter.1 hQ
    exact ⟨haQ, (mem_powersetCard.1 (mem_filter.1 hQ).1).2⟩
  omega

/-- **Distinct compatible pairs** by Hall's theorem: if `10 ≤ |T|` and `2|A| ≤ |T|(|T|-4)`, every
agent `a ∈ A` gets a compatible pair `f a ⊆ T`, with `a ∈ f a` if `a ∈ T` and `a` compatible with
both elements of `f a` if `a ∉ T`, and different agents get different pairs. -/
theorem exists_pairs {T A : Finset β} (hTF : T ⊆ F) (hAF : A ⊆ F) (hk : 10 ≤ T.card)
    (hN : 2 * A.card ≤ T.card * (T.card - 4)) :
    ∃ f : β → Finset β, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ compPairs comp T ∧
      (a ∈ T → a ∈ f a) ∧ (a ∉ T → ∀ u ∈ f a, comp a u) := by
  classical
  let Adm : β → Finset (Finset β) := fun a =>
    if a ∈ T then star comp T a else (compPairs comp T).filter (fun Q => ∀ u ∈ Q, comp a u)
  have hall : ∀ Y : Finset {x // x ∈ A}, Y.card ≤ (Y.biUnion fun a => Adm a.1).card := by
    intro Y
    set Y' := Y.map (Embedding.subtype (· ∈ A))
    have hYY : Y.biUnion (fun a => Adm a.1) = Y'.biUnion Adm := by
      ext Q; simp [Y']
    have hYc : Y'.card = Y.card := card_map _
    have hYA : Y'.card ≤ A.card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    have hY'F : Y' ⊆ F := fun x hx => hAF (by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2)
    rw [hYY, ← hYc]
    set N := Y'.biUnion Adm
    set YT := Y'.filter (· ∈ T)
    set YR := Y'.filter (· ∉ T)
    have hsplit : YT.card + YR.card = Y'.card := card_filter_add_card_filter_not _
    have hstar : YT.biUnion (star comp T) ⊆ N := by
      intro Q hQ
      obtain ⟨a, ha, hQa⟩ := mem_biUnion.1 hQ
      obtain ⟨haY, haT⟩ := mem_filter.1 ha
      exact mem_biUnion.2 ⟨a, haY, by simp only [Adm, if_pos haT]; exact hQa⟩
    have hT : YT.card * 6 ≤ 2 * N.card := by
      have := card_biUnion_star_ge hsymm hconf hTF (M := YT) fun a ha => (mem_filter.1 ha).2
      have h6 : YT.card * 6 ≤ YT.card * (T.card - 4) := Nat.mul_le_mul_left _ (by omega)
      have := card_le_card hstar
      omega
    by_cases hR7 : 7 ≤ YR.card
    · -- every compatible pair of `T` is admissible for some agent of `Y_R`
      have hsub : compPairs comp T ⊆ N := by
        intro Q hQ
        obtain ⟨hQ2, hQc⟩ := mem_filter.1 hQ
        obtain ⟨hQT, hQcard⟩ := mem_powersetCard.1 hQ2
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hQcard
        have huT : u ∈ T := hQT (by simp)
        have hvT : v ∈ T := hQT (by simp)
        have hC : (F.filter (fun w => w ≠ u ∧ ¬ comp u w) ∪
            F.filter (fun w => w ≠ v ∧ ¬ comp v w)).card < YR.card := by
          have := card_union_le (F.filter (fun w => w ≠ u ∧ ¬ comp u w))
            (F.filter (fun w => w ≠ v ∧ ¬ comp v w))
          have := hconf u (hTF huT)
          have := hconf v (hTF hvT)
          omega
        obtain ⟨r, hrR, hrC⟩ := exists_mem_notMem_of_card_lt_card hC
        obtain ⟨hrY, hrT⟩ := mem_filter.1 hrR
        have hrF := hY'F hrY
        have hru : comp u r := by
          by_contra h
          exact hrC (mem_union_left _ (mem_filter.2 ⟨hrF, fun e => hrT (e ▸ huT), h⟩))
        have hrv : comp v r := by
          by_contra h
          exact hrC (mem_union_right _ (mem_filter.2 ⟨hrF, fun e => hrT (e ▸ hvT), h⟩))
        refine mem_biUnion.2 ⟨r, hrY, ?_⟩
        simp only [Adm, if_neg hrT]
        refine mem_filter.2 ⟨hQ, fun w hw => ?_⟩
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hsymm _ _ hru
        · exact hsymm _ _ hrv
      have := card_compPairs_ge hsymm hconf hTF
      have := card_le_card hsub
      omega
    · by_cases hR0 : YR.card = 0
      · omega
      · -- an agent `r ∉ T` has at least `11` admissible pairs
        obtain ⟨r, hrR⟩ := card_pos.1 (by omega : 0 < YR.card)
        obtain ⟨hrY, hrT⟩ := mem_filter.1 hrR
        have hTr : T.card - 3 ≤ (T.filter (comp r)).card := by
          have hs := card_filter_add_card_filter_not (s := T) (comp r)
          have : (T.filter (fun v => ¬ comp r v)).card ≤ 3 := by
            refine le_trans (card_le_card fun v hv => ?_) (hconf r (hY'F hrY))
            obtain ⟨hvT, hn⟩ := mem_filter.1 hv
            exact mem_filter.2 ⟨hTF hvT, fun e => hrT (e ▸ hvT), hn⟩
          omega
        have hsub : compPairs comp (T.filter (comp r)) ⊆ N := by
          intro Q hQ
          obtain ⟨hQ2, hQc⟩ := mem_filter.1 hQ
          obtain ⟨hQT, hQcard⟩ := mem_powersetCard.1 hQ2
          refine mem_biUnion.2 ⟨r, hrY, ?_⟩
          simp only [Adm, if_neg hrT]
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2
            ⟨hQT.trans (filter_subset _ _), hQcard⟩, hQc⟩, fun w hw => (mem_filter.1 (hQT hw)).2⟩
        have h11 := card_compPairs_ge hsymm hconf ((filter_subset _ T).trans hTF)
          (S := T.filter (comp r))
        have h21 : 7 * 3 ≤ (T.filter (comp r)).card * ((T.filter (comp r)).card - 4) :=
          Nat.mul_le_mul (by omega) (by omega)
        have := card_le_card hsub
        omega
  obtain ⟨f, hf, hfA⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun a : {x // x ∈ A} => Adm a.1)).1 hall
  refine ⟨fun a => if h : a ∈ A then f ⟨a, h⟩ else ∅, fun a ha a' ha' h => ?_, fun a ha => ?_⟩
  · simp only [dif_pos (mem_coe.1 ha), dif_pos (mem_coe.1 ha')] at h
    exact congrArg Subtype.val (hf h)
  · simp only [dif_pos ha]
    have := hfA ⟨a, ha⟩
    by_cases haT : a ∈ T
    · simp only [Adm, if_pos haT] at this
      obtain ⟨h1, h2⟩ := mem_filter.1 this
      exact ⟨h1, fun _ => h2, fun h => absurd haT h⟩
    · simp only [Adm, if_neg haT] at this
      obtain ⟨h1, h2⟩ := mem_filter.1 this
      exact ⟨h1, fun h => absurd h haT, fun _ => h2⟩

end Pca.FlipGraph.PL
