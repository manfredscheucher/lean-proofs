/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Translate.LevelsConfined
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex quadrilaterals and `k`-edges

S. Felsner, *Geometric Graphs and Arrangements*, Vieweg 2004 (numbering as in the manuscript of
16 Dec 2003), Section 4.3, for 3-signotopes (abstract order types of points sorted by `x`, or simple
pseudoline arrangements).

For a 3-signotope `σ` the orientation of an ordered triple is `sgn3 σ` (`Translate.SigChirotope`).
`InTri σ x y z b`: `b` lies on the same side of each edge of the triangle `xyz` as the opposite
corner (the same definition as `ErdosSzekeres.InTriangle` for points). Four elements are in
**convex position** (`ConvexPos`) if none of them lies in the triangle of the other three;
`numConvex σ` is the number of such 4-sets (`□` in the book).

* **Felsner Lemma 4.11** (`numConvex_add_sum_lvl_mul`): `□ + Σ_{a<b} ℓ(a,b) ℓ(b,a) = 3 C(n,4)`,
  where `ℓ(a,b) = lvl σ a b` and `ℓ(b,a) = n - 2 - ℓ(a,b)` are the numbers of elements on the two
  sides of `ab`. The book's form `□ = Σ_k e_k ((n-2)/2 - k)² - (3/4) C(n,3)` is this identity
  rewritten with `4 ℓ ℓ' = (n-2)² - (ℓ - ℓ')²` (`four_mul_numConvex_add`). The proof is the
  book's double count of `Z`: a convex 4-set has 2 of its 3 splits into two pairs where the line
  of one pair separates the other pair, a non-convex one has 3 (`sepCount_add_convex`).
* **Felsner Thm 4.10**, corrected (`four_mul_numConvex_ge`):
  `4 □ ≥ ⌊n/2⌋ ⌊(n-1)/2⌋ ⌊(n-2)/2⌋ ⌊(n-3)/2⌋`, from Lemma 4.11 and Thm 4.16 by summation by
  parts (Felsner Cor 4.12). The book states `□ ≥ (3/8) C(n,4)` and omits the lower-order terms;
  that form is false for `n = 5` (five points with one convex quadrilateral). The exact bound is
  Ábrego and Fernández-Merchant, *A lower bound for the rectilinear crossing number*, Graphs
  Combin. 21 (2005) (also Lovász, Vesztergombi, Wagner, Welzl, Contemp. Math. 342 (2004)), whose
  leading term is `(3/8) C(n,4)`. For pseudolinear drawings `□` is the crossing number of the
  drawing of `K_n`. Better constants are known (`277/729`, Ábrego, Cetina, Fernández-Merchant,
  Leaños, Salazar, DCG 48 (2012)); they are not formalized here.
-/

open Finset

namespace Translate.Allowable

open Pca.Great.Sig Pca.FlipGraph.PL.FK

variable {n : ℕ}

/-! ## Triangles, separation, convex position -/

/-- `b` lies in the triangle `xyz`: on the same side of each edge as the opposite corner. -/
def InTri (σ : Finset (Fin n) → Bool) (x y z b : Fin n) : Prop :=
  sgn3 σ x y z * sgn3 σ x y b = 1 ∧ sgn3 σ x y z * sgn3 σ y z b = 1 ∧
    sgn3 σ x y z * sgn3 σ z x b = 1

/-- Four elements in **convex position**: none lies in the triangle of the other three. -/
def ConvexPos (σ : Finset (Fin n) → Bool) (a b c d : Fin n) : Prop :=
  ¬ InTri σ b c d a ∧ ¬ InTri σ a c d b ∧ ¬ InTri σ a b d c ∧ ¬ InTri σ a b c d

/-- The line `vw` separates `u` and `x`. -/
def Sep (σ : Finset (Fin n) → Bool) (v w u x : Fin n) : Prop := sgn3 σ v w u * sgn3 σ v w x = -1

instance (σ : Finset (Fin n) → Bool) (x y z b : Fin n) : Decidable (InTri σ x y z b) := by
  unfold InTri; infer_instance

instance (σ : Finset (Fin n) → Bool) (a b c d : Fin n) : Decidable (ConvexPos σ a b c d) := by
  unfold ConvexPos; infer_instance

instance (σ : Finset (Fin n) → Bool) (v w u x : Fin n) : Decidable (Sep σ v w u x) := by
  unfold Sep; infer_instance

/-- The sorted quadruples `a < b < c < d`. -/
def quads (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  univ.filter fun q : Fin n × Fin n × Fin n × Fin n => q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2

/-- The number `□` of 4-sets in convex position. -/
def numConvex (σ : Finset (Fin n) → Bool) : ℕ :=
  ((quads n).filter fun q => ConvexPos σ q.1 q.2.1 q.2.2.1 q.2.2.2).card

/-- The three splits of a sorted 4-set into two pairs, each with either pair first. -/
def split (q : Fin n × Fin n × Fin n × Fin n) : Fin 6 → (Fin n × Fin n) × (Fin n × Fin n)
  | 0 => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
  | 1 => ((q.1, q.2.2.1), (q.2.1, q.2.2.2))
  | 2 => ((q.1, q.2.2.2), (q.2.1, q.2.2.1))
  | 3 => ((q.2.1, q.2.2.1), (q.1, q.2.2.2))
  | 4 => ((q.2.1, q.2.2.2), (q.1, q.2.2.1))
  | 5 => ((q.2.2.1, q.2.2.2), (q.1, q.2.1))

/-- The number of splits `(P, Q)` of a 4-set where the line of `P` separates `Q`. -/
def sepCount (σ : Finset (Fin n) → Bool) (q : Fin n × Fin n × Fin n × Fin n) : ℕ :=
  ∑ i : Fin 6, if Sep σ (split q i).1.1 (split q i).1.2 (split q i).2.1 (split q i).2.2 then 1
    else 0

lemma sgn3_perm (σ : Finset (Fin n) → Bool) {x y z : Fin n} (h1 : x < y) (h2 : y < z) :
    sgn3 σ x y z = bsign (σ {x, y, z}) ∧ sgn3 σ y z x = bsign (σ {x, y, z}) ∧
      sgn3 σ z x y = bsign (σ {x, y, z}) ∧ sgn3 σ y x z = -bsign (σ {x, y, z}) ∧
      sgn3 σ x z y = -bsign (σ {x, y, z}) ∧ sgn3 σ z y x = -bsign (σ {x, y, z}) := by
  have e := sgn3_of_lt σ h1 h2
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sgn3_rot, e]
  · rw [sgn3_rot, sgn3_rot, e]
  · rw [sgn3_swap12, e]
  · rw [sgn3_swap23, e]
  · rw [sgn3_swap13, e]

/-- **The local count** (proof of Felsner Lemma 4.11): a 4-set in convex position has two
separating splits (its diagonals), a non-convex one three. -/
theorem sepCount_add_convex {σ : Finset (Fin n) → Bool} (hσ : IsSig σ)
    {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ quads n) :
    sepCount σ q + (if ConvexPos σ q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) = 3 := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [quads, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hab, hbc, hcd⟩ := hq
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := sgn3_perm σ hab hbc
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sgn3_perm σ hab (hbc.trans hcd)
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sgn3_perm σ (hab.trans hbc) hcd
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := sgn3_perm σ hbc hcd
  have h := hσ a b c d hab hbc hcd
  simp only [sepCount, Fin.sum_univ_six, split, Sep, ConvexPos, InTri, p1, p2, p5, q1, q2, q3, q5, q6,
    r1, r2, r3, r4, r5, s1, s2, s5]
  generalize σ {a, b, c} = x1 at *
  generalize σ {a, b, d} = x2 at *
  generalize σ {a, c, d} = x3 at *
  generalize σ {b, c, d} = x4 at *
  revert h
  cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

/-! ## Double counting -/

lemma sign_mul_eq_neg_one {s t : SignType} (h : s * t = -1) : (s = -1 ∧ t = 1) ∨ (s = 1 ∧ t = -1) := by
  cases s <;> cases t <;> simp_all

/-- `ℓ(v,w) ℓ(w,v)` is the number of pairs separated by the line `vw`. -/
lemma lvl_mul_lvl (σ : Finset (Fin n) → Bool) (v w : Fin n) :
    lvl σ v w * lvl σ w v = ((pairs n).filter fun p => Sep σ v w p.1 p.2).card := by
  set R := univ.filter fun z => sgn3 σ v w z = -1
  set L := univ.filter fun z => sgn3 σ v w z = 1
  have hR : lvl σ v w = R.card := rfl
  have hL : lvl σ w v = L.card := by
    unfold lvl
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, L, sgn3_swap12 σ v w z, neg_eq_iff_eq_neg]
    rfl
  rw [hR, hL, ← card_product]
  refine card_bij (fun p _ => if p.1 < p.2 then p else (p.2, p.1)) (fun p hp => ?_)
    (fun p hp p' hp' e => ?_) (fun p hp => ?_)
  · simp only [mem_product, R, L, mem_filter, mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := fun e => by rw [e, hp.2] at hp; exact absurd hp.1 (by decide)
    rw [mem_filter]
    unfold Sep
    split_ifs with h
    · exact ⟨mem_pairs.2 h, by rw [hp.1, hp.2]; decide⟩
    · exact ⟨mem_pairs.2 (lt_of_le_of_ne (not_lt.1 h) hne.symm), by rw [hp.1, hp.2]; decide⟩
  · simp only [mem_product, R, L, mem_filter, mem_univ, true_and] at hp hp'
    split_ifs at e with h1 h2 h2
    · exact e
    · rw [Prod.ext_iff] at e
      simp only at e
      rw [e.1] at hp; rw [hp'.2] at hp; exact absurd hp.1 (by decide)
    · rw [Prod.ext_iff] at e
      simp only at e
      rw [e.1] at hp; rw [hp'.1] at hp; exact absurd hp.2 (by decide)
    · rw [Prod.ext_iff] at e
      simp only at e
      exact Prod.ext e.2 e.1
  · rw [mem_filter, mem_pairs] at hp
    unfold Sep at hp
    rcases sign_mul_eq_neg_one hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨p, ?_, by simp [hp.1]⟩
      simp only [mem_product, R, L, mem_filter, mem_univ, true_and]
      exact ⟨h1, h2⟩
    · refine ⟨(p.2, p.1), ?_, by simp [hp.1.not_gt]⟩
      simp only [mem_product, R, L, mem_filter, mem_univ, true_and]
      exact ⟨h2, h1⟩

lemma split_mem {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ quads n) (i : Fin 6) :
    (split q i).1 ∈ pairs n ∧ (split q i).2 ∈ pairs n := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [quads, mem_filter, mem_univ, true_and] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  simp only [mem_pairs]
  fin_cases i <;> simp [split] <;> refine ⟨?_, ?_⟩ <;>
    first | assumption | exact h1.trans h2 | exact h2.trans h3 | exact h1.trans (h2.trans h3)

lemma split_inj {q q' : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ quads n) (hq' : q' ∈ quads n)
    {i i' : Fin 6} (h : split q i = split q' i') : q = q' ∧ i = i' := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := q'
  simp only [quads, mem_filter, mem_univ, true_and, Fin.lt_def] at hq hq'
  fin_cases i <;> fin_cases i' <;>
    simp only [split, Prod.mk.injEq, Fin.ext_iff] at h <;>
    simp only [Prod.mk.injEq, Fin.ext_iff, and_true] <;> omega

/-- `Σ_{a<b} ℓ(a,b) ℓ(b,a)` counts the separating splits of all 4-sets (the book's `Z / 2`). -/
theorem sum_lvl_mul (σ : Finset (Fin n) → Bool) :
    ∑ p ∈ pairs n, lvl σ p.1 p.2 * lvl σ p.2 p.1 = ∑ q ∈ quads n, sepCount σ q := by
  simp only [lvl_mul_lvl, sepCount]
  have hL : ∑ p ∈ pairs n, ((pairs n).filter fun p' => Sep σ p.1 p.2 p'.1 p'.2).card =
      ((pairs n ×ˢ pairs n).filter fun x => Sep σ x.1.1 x.1.2 x.2.1 x.2.2).card := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    refine sum_congr rfl fun p _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  have hR : ∑ q ∈ quads n, ∑ i : Fin 6, (if Sep σ (split q i).1.1 (split q i).1.2 (split q i).2.1
      (split q i).2.2 then 1 else 0) = ((quads n ×ˢ (univ : Finset (Fin 6))).filter fun x =>
        Sep σ (split x.1 x.2).1.1 (split x.1 x.2).1.2 (split x.1 x.2).2.1
          (split x.1 x.2).2.2).card := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
  rw [hL, hR]
  symm
  refine card_bij (fun x _ => split x.1 x.2) (fun x hx => ?_) (fun x hx x' hx' e => ?_)
    (fun y hy => ?_)
  · rw [mem_filter, mem_product] at hx ⊢
    exact ⟨split_mem hx.1.1 x.2, hx.2⟩
  · rw [mem_filter, mem_product] at hx hx'
    obtain ⟨e1, e2⟩ := split_inj hx.1.1 hx'.1.1 e
    exact Prod.ext e1 e2
  · rw [mem_filter, mem_product, mem_pairs, mem_pairs] at hy
    obtain ⟨⟨hvw, hux⟩, hs⟩ := hy
    obtain ⟨⟨v, w⟩, ⟨u, x⟩⟩ := y
    simp only at hvw hux hs
    have hne : u ≠ v ∧ u ≠ w ∧ x ≠ v ∧ x ≠ w := by
      unfold Sep at hs
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> subst e <;>
        simp [sgn3, ori_self] at hs
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at hvw hux hne
    have mem : ∀ a b c d : Fin n, (a : ℕ) < b → (b : ℕ) < c → (c : ℕ) < d →
        (a, b, c, d) ∈ quads n := fun a b c d h1 h2 h3 => by
      simp only [quads, mem_filter, mem_univ, true_and, Fin.lt_def]; exact ⟨h1, h2, h3⟩
    have fin : ∀ (q : Fin n × Fin n × Fin n × Fin n) (i : Fin 6), q ∈ quads n →
        split q i = ((v, w), (u, x)) → ∃ a, ∃ (_ : a ∈ (quads n ×ˢ (univ : Finset (Fin 6))).filter
          fun x => Sep σ (split x.1 x.2).1.1 (split x.1 x.2).1.2 (split x.1 x.2).2.1
            (split x.1 x.2).2.2), split a.1 a.2 = ((v, w), (u, x)) :=
      fun q i hq e => ⟨(q, i), by rw [mem_filter, mem_product]; exact ⟨⟨hq, mem_univ _⟩,
        by simp only [e]; exact hs⟩, e⟩
    rcases Nat.lt_or_ge (w : ℕ) u with h1 | h1
    · exact fin (v, w, u, x) 0 (mem _ _ _ _ hvw (by simpa using h1) hux) rfl
    rcases Nat.lt_or_ge (x : ℕ) v with h2 | h2
    · exact fin (u, x, v, w) 5 (mem _ _ _ _ hux (by simpa using h2) hvw) rfl
    rcases Nat.lt_or_ge (u : ℕ) v with h3 | h3
    · rcases Nat.lt_or_ge (x : ℕ) w with h4 | h4
      · exact fin (u, v, x, w) 4 (mem _ _ _ _ h3 (by omega) (by omega)) rfl
      · exact fin (u, v, w, x) 3 (mem _ _ _ _ h3 hvw (by omega)) rfl
    · rcases Nat.lt_or_ge (x : ℕ) w with h4 | h4
      · exact fin (v, u, x, w) 2 (mem _ _ _ _ (by omega) hux (by omega)) rfl
      · exact fin (v, u, w, x) 1 (mem _ _ _ _ (by omega) (by omega) (by omega)) rfl

/-- There are `C(n, 4)` sorted quadruples. -/
lemma card_quads : (quads n).card = n.choose 4 := by
  have e : (powersetCard 4 (univ : Finset (Fin n))).card = n.choose 4 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← e]
  refine card_bij (fun q _ => {q.1, q.2.1, q.2.2.1, q.2.2.2}) (fun q hq => ?_)
    (fun q hq q' hq' h => ?_) (fun S hS => ?_)
  · obtain ⟨a, b, c, d⟩ := q
    simp only [quads, mem_filter, mem_univ, true_and, Fin.lt_def] at hq
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
      simp [Fin.ext_iff] <;> omega
  · obtain ⟨a, b, c, d⟩ := q
    obtain ⟨a', b', c', d'⟩ := q'
    simp only [quads, mem_filter, mem_univ, true_and, Fin.lt_def] at hq hq'
    simp only at h
    have m : ∀ z, z ∈ ({a, b, c, d} : Finset (Fin n)) ↔ z ∈ ({a', b', c', d'} : Finset (Fin n)) :=
      fun z => by rw [h]
    have ha := (m a).1 (by simp)
    have hb := (m b).1 (by simp)
    have hc := (m c).1 (by simp)
    have hd := (m d).1 (by simp)
    have ha' := (m a').2 (by simp)
    have hb' := (m b').2 (by simp)
    have hc' := (m c').2 (by simp)
    have hd' := (m d').2 (by simp)
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha hb hc hd ha' hb' hc' hd'
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  · rw [mem_powersetCard] at hS
    set e := S.orderEmbOfFin hS.2
    have hm : ∀ i j : Fin 4, i < j → e i < e j := fun i j h => e.strictMono h
    refine ⟨(e 0, e 1, e 2, e 3), ?_, ?_⟩
    · simp only [quads, mem_filter, mem_univ, true_and]
      exact ⟨hm 0 1 (by decide), hm 1 2 (by decide), hm 2 3 (by decide)⟩
    · ext z
      have hr := S.range_orderEmbOfFin hS.2
      constructor
      · intro hz
        simp only [mem_insert, mem_singleton] at hz
        have : ∀ i, e i ∈ S := fun i => by
          have : e i ∈ Set.range e := ⟨i, rfl⟩
          rw [hr] at this; exact this
        rcases hz with rfl | rfl | rfl | rfl <;> exact this _
      · intro hz
        have : z ∈ Set.range e := by rw [hr]; exact hz
        obtain ⟨i, rfl⟩ := this
        fin_cases i <;> simp

/-- **Felsner Lemma 4.11** (signotope form): `□ + Σ_{a<b} ℓ(a,b) ℓ(b,a) = 3 C(n, 4)`. -/
theorem numConvex_add_sum_lvl_mul {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    numConvex σ + ∑ p ∈ pairs n, lvl σ p.1 p.2 * lvl σ p.2 p.1 = 3 * n.choose 4 := by
  rw [sum_lvl_mul, numConvex, card_eq_sum_ones, sum_filter, ← sum_add_distrib, ← card_quads,
    card_eq_sum_ones, mul_sum, mul_one]
  refine sum_congr rfl fun q hq => ?_
  rw [add_comm]
  exact sepCount_add_convex hσ hq

/-! ## Summation by parts (Felsner Cor 4.12) and the lower bound -/

/-- The smaller side of the pair `p`. -/
def minSide (σ : Finset (Fin n) → Bool) (p : Fin n × Fin n) : ℕ :=
  min (lvl σ p.1 p.2) (lvl σ p.2 p.1)

/-- `4 ℓ ℓ' + (ℓ - ℓ')² = (n-2)²`, with `|ℓ - ℓ'| = n - 2 - 2 min(ℓ, ℓ')`. -/
lemma four_lvl_mul (σ : Finset (Fin n) → Bool) {p : Fin n × Fin n} (hp : p ∈ pairs n) :
    4 * (lvl σ p.1 p.2 * lvl σ p.2 p.1) + (n - 2 - 2 * minSide σ p) ^ 2 = (n - 2) ^ 2 := by
  have e := lvl_add_lvl σ (mem_pairs.1 hp).ne
  unfold minSide
  rcases le_total (lvl σ p.1 p.2) (lvl σ p.2 p.1) with h | h
  · rw [min_eq_left h]
    obtain ⟨f, hf⟩ : ∃ f, lvl σ p.2 p.1 = lvl σ p.1 p.2 + f := ⟨_, (Nat.add_sub_of_le h).symm⟩
    rw [hf] at e ⊢
    rw [show n - 2 - 2 * lvl σ p.1 p.2 = f by omega, ← e]
    ring
  · rw [min_eq_right h]
    obtain ⟨f, hf⟩ : ∃ f, lvl σ p.1 p.2 = lvl σ p.2 p.1 + f := ⟨_, (Nat.add_sub_of_le h).symm⟩
    rw [hf] at e ⊢
    rw [show n - 2 - 2 * lvl σ p.2 p.1 = f by omega, ← e]
    ring

/-- **Felsner Lemma 4.11** (book form, times 4):
`4 □ + C(n,2) (n-2)² = 12 C(n,4) + Σ_{a<b} (n - 2 - 2 min(ℓ(a,b), ℓ(b,a)))²`, i.e.
`4 □ = Σ_{pairs} (n - 2 - 2k)² - 3 C(n,3)` summed over the `k`-edges. -/
theorem four_mul_numConvex_add {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    4 * numConvex σ + n.choose 2 * (n - 2) ^ 2 =
      12 * n.choose 4 + ∑ p ∈ pairs n, (n - 2 - 2 * minSide σ p) ^ 2 := by
  have h := numConvex_add_sum_lvl_mul hσ
  have h2 : ∑ p ∈ pairs n, (4 * (lvl σ p.1 p.2 * lvl σ p.2 p.1) + (n - 2 - 2 * minSide σ p) ^ 2) =
      n.choose 2 * (n - 2) ^ 2 := by
    rw [sum_congr rfl fun p hp => four_lvl_mul σ hp, sum_const, card_pairs, smul_eq_mul]
  rw [sum_add_distrib, ← mul_sum] at h2
  omega

/-- Layer-cake decomposition of `(N - 2D)²` for `D ≤ K`, `2K ≤ N`. -/
lemma sq_layer {N K D : ℕ} (hD : D ≤ K) (hK : 2 * K ≤ N) :
    (N - 2 * D) ^ 2 = (N - 2 * K) ^ 2 +
      ∑ k ∈ range K, if D ≤ k then 4 * (N - 1 - 2 * k) else 0 := by
  induction K with
  | zero => rw [Nat.le_zero.1 hD]; simp
  | succ K ih =>
    rw [sum_range_succ]
    rcases Nat.lt_or_ge K D with h | h
    · have hD' : D = K + 1 := by omega
      subst hD'
      rw [if_neg (by omega), sum_congr rfl fun k hk => if_neg (by simp at hk; omega)]
      simp
    · rw [if_pos h, ih h (by omega)]
      obtain ⟨x, rfl⟩ : ∃ x, N = 2 * (K + 1) + x := ⟨N - 2 * (K + 1), by omega⟩
      rw [show 2 * (K + 1) + x - 2 * (K + 1) = x by omega,
        show 2 * (K + 1) + x - 2 * K = x + 2 by omega,
        show 2 * (K + 1) + x - 1 - 2 * K = x + 1 by omega]
      ring

/-- Summing the layers: `Σ_p (n - 2 - 2 D_p)² = C(n,2) r + Σ_{k<K} 4 (n - 3 - 2k) #{p | D_p ≤ k}`,
with `K = ⌊(n-2)/2⌋` and `r = (n - 2 - 2K)²`. -/
lemma sum_sq_minSide (σ : Finset (Fin n) → Bool) :
    ∑ p ∈ pairs n, (n - 2 - 2 * minSide σ p) ^ 2 =
      n.choose 2 * (n - 2 - 2 * ((n - 2) / 2)) ^ 2 +
        ∑ k ∈ range ((n - 2) / 2),
          4 * (n - 2 - 1 - 2 * k) * ((pairs n).filter fun p => minSide σ p ≤ k).card := by
  have hD : ∀ p ∈ pairs n, minSide σ p ≤ (n - 2) / 2 := fun p hp => by
    have := lvl_add_lvl σ (mem_pairs.1 hp).ne
    unfold minSide
    omega
  rw [sum_congr rfl fun p hp => sq_layer (hD p hp) (Nat.mul_div_le (n - 2) 2 |>.trans_eq'
    (by ring)), sum_add_distrib, sum_const, card_pairs, smul_eq_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_comm]

lemma sum_choose_two : ∀ K : ℕ, ∑ k ∈ range K, (k + 2).choose 2 = (K + 2).choose 3
  | 0 => rfl
  | K + 1 => by
    rw [sum_range_succ, sum_choose_two K]
    have := Nat.choose_succ_succ (K + 2) 2
    rw [show K + 1 + 2 = K + 2 + 1 by ring, this, add_comm]

lemma choose_three_mul (m : ℕ) : (m + 3).choose 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
  rw [show (6 : ℕ) = Nat.factorial 3 by rfl, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ]
  ring

lemma choose_four_mul (m : ℕ) : (m + 4).choose 4 * 24 = (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
  rw [show (24 : ℕ) = Nat.factorial 4 by rfl, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial_succ]
  ring

lemma choose_two_mul' (m : ℕ) : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
  have := choose_two_mul (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring] at this
  exact this

/-- The weighted sum of the lower bounds `3 C(k+2, 2)`, even case `n - 2 = 2K`. -/
lemma sum_even (K : ℕ) :
    ∑ k ∈ range K, 4 * (2 * K - 1 - 2 * k) * (3 * (k + 2).choose 2) = K * (K + 1) ^ 2 * (K + 2) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hs : ∑ k ∈ range (K + 1), 4 * (2 * (K + 1) - 1 - 2 * k) * (3 * (k + 2).choose 2) =
        ∑ k ∈ range K, 4 * (2 * K - 1 - 2 * k) * (3 * (k + 2).choose 2) +
          24 * ∑ k ∈ range K, (k + 2).choose 2 + 12 * (K + 2).choose 2 := by
      rw [sum_range_succ, mul_sum, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [show 2 * (K + 1) - 1 - 2 * k = (2 * K - 1 - 2 * k) + 2 by simp at hk; omega]
        ring
      · rw [show 2 * (K + 1) - 1 - 2 * K = 1 by omega]
        ring
    rw [hs, ih, sum_choose_two]
    have h3 := choose_three_mul (K - 1)
    have h2 := choose_two_mul' K
    rcases K with _ | K
    · simp
    · simp only [show K + 1 - 1 = K by omega, show K + 3 = K + 1 + 2 by ring] at h3
      nlinarith [h3, h2]

/-- The weighted sum of the lower bounds `3 C(k+2, 2)`, odd case `n - 2 = 2K + 1`. -/
lemma sum_odd (K : ℕ) :
    ∑ k ∈ range K, 4 * (2 * K + 1 - 1 - 2 * k) * (3 * (k + 2).choose 2) =
      K * (K + 1) * (K + 2) * (K + 3) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hs : ∑ k ∈ range (K + 1), 4 * (2 * (K + 1) + 1 - 1 - 2 * k) * (3 * (k + 2).choose 2) =
        ∑ k ∈ range K, 4 * (2 * K + 1 - 1 - 2 * k) * (3 * (k + 2).choose 2) +
          24 * ∑ k ∈ range K, (k + 2).choose 2 + 24 * (K + 2).choose 2 := by
      rw [sum_range_succ, mul_sum, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [show 2 * (K + 1) + 1 - 1 - 2 * k = (2 * K + 1 - 1 - 2 * k) + 2 by simp at hk; omega]
        ring
      · rw [show 2 * (K + 1) + 1 - 1 - 2 * K = 2 by omega]
        ring
    rw [hs, ih, sum_choose_two]
    have h2 := choose_two_mul' K
    rcases K with _ | K
    · simp
    · have h3 := choose_three_mul K
      rw [show K + 1 + 2 = K + 3 by ring]
      nlinarith [h3, h2]

/-- **Felsner Thm 4.10**, exact form (Ábrego–Fernández-Merchant; Lovász–Vesztergombi–Wagner–Welzl):
every 3-signotope on `n` elements (every simple pseudoline arrangement, every abstract order type)
has `4 □ ≥ ⌊n/2⌋ ⌊(n-1)/2⌋ ⌊(n-2)/2⌋ ⌊(n-3)/2⌋` 4-sets in convex position; the right-hand side
is `(3/2) C(n,4) + O(n³)`. -/
theorem four_mul_numConvex_ge {σ : Finset (Fin n) → Bool} (hσ : IsSig σ) :
    (n / 2) * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) ≤ 4 * numConvex σ := by
  have h := four_mul_numConvex_add hσ
  rw [sum_sq_minSide] at h
  -- the `(< k+1)`-edges: at least `3 C(k+2, 2)` of them (Thm 4.16)
  have hE : ∀ k ∈ range ((n - 2) / 2),
      3 * (k + 2).choose 2 ≤ ((pairs n).filter fun p => minSide σ p ≤ k).card := by
    intro k hk
    rw [mem_range] at hk
    have := card_le_kEdges hσ (k := k + 1) (by omega)
    refine this.trans_eq (congrArg card (filter_congr fun p _ => ?_))
    unfold minSide
    omega
  have hsum := sum_le_sum fun k hk => Nat.mul_le_mul_left (4 * (n - 2 - 1 - 2 * k)) (hE k hk)
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `n = 2t`
    rcases t with _ | _ | K
    · simp [show n = 0 by omega]
    · simp [show n = 2 by omega]
    have hn : n = 2 * K + 4 := by omega
    subst hn
    have e1 : (2 * K + 4 - 2) / 2 = K + 1 := by omega
    rw [e1] at h hsum
    rw [show 2 * K + 4 - 2 - 2 * (K + 1) = 0 by omega] at h
    have hS : ∑ k ∈ range (K + 1), 4 * (2 * K + 4 - 2 - 1 - 2 * k) * (3 * (k + 2).choose 2) =
        (K + 1) * (K + 1 + 1) ^ 2 * (K + 1 + 2) := by
      rw [← sum_even (K + 1)]
      refine sum_congr rfl fun k _ => ?_
      rw [show 2 * K + 4 - 2 - 1 - 2 * k = 2 * (K + 1) - 1 - 2 * k by omega]
    rw [hS] at hsum
    rw [show 2 * K + 4 - 2 = 2 * K + 2 by omega] at h hsum
    rw [show (2 * K + 4) / 2 = K + 2 by omega, show (2 * K + 4 - 1) / 2 = K + 1 by omega,
      show (2 * K + 4 - 2) / 2 = K + 1 by omega, show (2 * K + 4 - 3) / 2 = K by omega]
    have c4 := choose_four_mul (2 * K)
    have c2 := choose_two_mul' (2 * K + 2)
    rw [show 2 * K + 2 + 2 = 2 * K + 4 by ring] at c2
    have c2' : (2 * K + 4).choose 2 * (2 * K + 2) ^ 2 * 2 =
        (2 * K + 4) * (2 * K + 2 + 1) * (2 * K + 2) ^ 2 := by rw [mul_right_comm, c2]
    linarith
  · -- `n = 2t + 1`
    rcases t with _ | _ | K
    · simp [show n = 1 by omega]
    · simp [show n = 3 by omega]
    have hn : n = 2 * K + 5 := by omega
    subst hn
    have e1 : (2 * K + 5 - 2) / 2 = K + 1 := by omega
    rw [e1] at h hsum
    rw [show 2 * K + 5 - 2 - 2 * (K + 1) = 1 by omega] at h
    have hS : ∑ k ∈ range (K + 1), 4 * (2 * K + 5 - 2 - 1 - 2 * k) * (3 * (k + 2).choose 2) =
        (K + 1) * (K + 1 + 1) * (K + 1 + 2) * (K + 1 + 3) := by
      rw [← sum_odd (K + 1)]
      refine sum_congr rfl fun k _ => ?_
      rw [show 2 * K + 5 - 2 - 1 - 2 * k = 2 * (K + 1) + 1 - 1 - 2 * k by omega]
    rw [hS] at hsum
    rw [show 2 * K + 5 - 2 = 2 * K + 3 by omega] at h hsum
    rw [show (2 * K + 5) / 2 = K + 2 by omega, show (2 * K + 5 - 1) / 2 = K + 2 by omega,
      show (2 * K + 5 - 2) / 2 = K + 1 by omega, show (2 * K + 5 - 3) / 2 = K + 1 by omega]
    have c4 := choose_four_mul (2 * K + 1)
    rw [show 2 * K + 1 + 4 = 2 * K + 5 by ring] at c4
    have c2 := choose_two_mul' (2 * K + 3)
    rw [show 2 * K + 3 + 2 = 2 * K + 5 by ring] at c2
    have c2' : (2 * K + 5).choose 2 * (2 * K + 3) ^ 2 * 2 =
        (2 * K + 5) * (2 * K + 3 + 1) * (2 * K + 3) ^ 2 := by rw [mul_right_comm, c2]
    linarith

end Translate.Allowable
