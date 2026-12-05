/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Trees: acyclic with `n - 1` edges

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Proposition 1.1: for a graph on `n` vertices, being a tree, being connected with
`n - 1` edges and being acyclic with `n - 1` edges are equivalent. Mathlib has the first
equivalence (`SimpleGraph.isTree_iff_connected_and_card`); `isTree_iff_isAcyclic_and_card` adds
the third: extend the acyclic graph to a spanning tree of the complete graph; with the same number
of edges they coincide.
-/

namespace GeometricGraphs

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **Felsner Prop 1.1 (a) ⇔ (c)**: a graph on `n` vertices is a tree iff it is acyclic and has
`n - 1` edges. -/
theorem isTree_iff_isAcyclic_and_card :
    G.IsTree ↔ G.IsAcyclic ∧ Nat.card G.edgeSet + 1 = Nat.card V := by
  constructor
  · intro h
    exact ⟨h.isAcyclic, (isTree_iff_connected_and_card.1 h).2⟩
  · rintro ⟨hG, hcard⟩
    have : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Nat.card_of_isEmpty] at hcard
    obtain ⟨F, hGF, -, hF⟩ := (connected_top : (⊤ : SimpleGraph V).Connected)
      |>.exists_isTree_le_of_le_of_isAcyclic le_top hG
    have hFc := (isTree_iff_connected_and_card.1 hF).2
    have hsub : G.edgeSet ⊆ F.edgeSet := edgeSet_mono hGF
    have heq : G.edgeSet = F.edgeSet := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      omega
    rwa [edgeSet_inj.1 heq]

end GeometricGraphs
