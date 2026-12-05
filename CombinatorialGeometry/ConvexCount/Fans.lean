/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ConvexCount.Chains
import ConvexCount.Geometry

/-!
# Fans of a real point set are its convex polygons

For points `P : Fin n → ℝ × ℝ`, `realOracle P` reads `pos` from the sign of `det3` and `above`
from the lexicographic order `(y, x)`. For a lowest vertex `s`, a list `L ∈ fans s m` is the
counterclockwise vertex sequence after `s` of a convex `(m + 3)`-gon with lowest vertex `s`:

* `fan_props`: all vertices lie above `s`, they are in strict angular order about `s`, and all
  their triples are left turns (from the consecutive ones, `five_point`);
* `convexIndependent_of_fan`: `insert s L.toFinset` is in convex position;
* `exists_fan`: conversely (general position), every convex `(m + 3)`-set with lowest vertex `s`
  arises from a unique such list (`card_fans`).

Main result: `count_eq_card`, the algorithm counts the convex `k`-gons.
-/

namespace ConvexCount

open OrderTypes ErdosSzekeres Finset

/-! ### Sorted lists for a relation that is a strict total order on a finite set -/

section Sorted

variable {α : Type*} [DecidableEq α] (r : α → α → Prop)

theorem exists_min_of_total (A : Finset α) (hA : A.Nonempty)
    (htot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r a b ∨ r b a)
    (htr : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, r a b → r b c → r a c) :
    ∃ m ∈ A, ∀ b ∈ A, b ≠ m → r m b := by
  induction A using Finset.induction_on with
  | empty => simp at hA
  | insert a A ha ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, fun b hb hba => by simp at hb; exact absurd hb hba⟩
    obtain ⟨m, hm, hmin⟩ := ih hne
      (fun x hx y hy => htot x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      (fun x hx y hy z hz => htr x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) z
        (mem_insert_of_mem hz))
    have ham : a ≠ m := fun h => ha (h ▸ hm)
    rcases htot a (mem_insert_self a A) m (mem_insert_of_mem hm) ham with h | h
    · refine ⟨a, mem_insert_self a A, fun b hb hba => ?_⟩
      rcases mem_insert.1 hb with rfl | hb
      · exact absurd rfl hba
      by_cases hbm : b = m
      · exact hbm ▸ h
      exact htr a (mem_insert_self _ _) m (mem_insert_of_mem hm) b (mem_insert_of_mem hb) h
        (hmin b hb hbm)
    · refine ⟨m, mem_insert_of_mem hm, fun b hb hbm => ?_⟩
      rcases mem_insert.1 hb with rfl | hb
      · exact h
      exact hmin b hb hbm

theorem exists_sorted (A : Finset α) (htot : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r a b ∨ r b a)
    (htr : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, r a b → r b c → r a c) :
    ∃ L : List α, L.Pairwise r ∧ L.Nodup ∧ L.toFinset = A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp⟩
    obtain ⟨m, hm, hmin⟩ := exists_min_of_total r A hne htot htr
    obtain ⟨L, hp, hnd, hL⟩ := ih (A.erase m) (erase_ssubset hm)
      (fun x hx y hy => htot x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
      (fun x hx y hy z hz => htr x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) z
        (mem_of_mem_erase hz))
    have hmem : ∀ b, b ∈ L ↔ b ∈ A.erase m := fun b => by rw [← hL, List.mem_toFinset]
    refine ⟨m :: L, List.pairwise_cons.2 ⟨fun b hb => ?_, hp⟩, List.nodup_cons.2 ⟨?_, hnd⟩, ?_⟩
    · have := (hmem b).1 hb
      exact hmin b (mem_of_mem_erase this) (ne_of_mem_erase this)
    · intro h; simpa using (hmem m).1 h
    · rw [List.toFinset_cons, hL, insert_erase hm]

theorem eq_of_pairwise (hasymm : ∀ a b, r a b → ¬ r b a) :
    ∀ {L₁ L₂ : List α}, L₁.Pairwise r → L₂.Pairwise r → L₁.toFinset = L₂.toFinset → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: t, _, _, h => by simp at h; exact absurd h.symm (insert_ne_empty _ _)
  | a :: t, [], _, _, h => by simp at h
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hirr : ∀ x, ¬ r x x := fun x hx => hasymm x x hx hx
    have ha₁ : a ∉ t₁ := fun hm => hirr a (h₁.1 a hm)
    have hb₂ : b ∉ t₂ := fun hm => hirr b (h₂.1 b hm)
    have mem : ∀ x, x ∈ a :: t₁ ↔ x ∈ b :: t₂ := fun x => by
      rw [← List.mem_toFinset, h, List.mem_toFinset]
    obtain rfl : a = b := by
      by_contra hne
      have ha₂ : a ∈ t₂ := by
        have := (mem a).1 (by simp); simp at this; tauto
      have hb₁ : b ∈ t₁ := by
        have := (mem b).2 (by simp); simp at this; tauto
      exact hasymm a b (h₁.1 b hb₁) (h₂.1 a ha₂)
    have ht : t₁.toFinset = t₂.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      constructor
      · intro hx
        have := (mem x).1 (by simp [hx])
        rcases List.mem_cons.1 this with rfl | h
        · exact absurd hx ha₁
        · exact h
      · intro hx
        have := (mem x).2 (by simp [hx])
        rcases List.mem_cons.1 this with rfl | h
        · exact absurd hx hb₂
        · exact h
    rw [eq_of_pairwise hasymm h₁.2 h₂.2 ht]

end Sorted

/-! ### The oracle of a real point set -/

variable {n : ℕ} (P : Fin n → ℝ × ℝ)

/-- The oracle of a planar point set: orientations from `det3`, `above` from the lexicographic
order `(y, x)`. -/
noncomputable def realOracle : Oracle n where
  pos a b c := decide (0 < det3 (P a) (P b) (P c))
  above s p := decide (key (P s) < key (P p))

/-- `s` is the lowest point of `T`. -/
def IsLowest (s : Fin n) (T : Finset (Fin n)) : Prop :=
  s ∈ T ∧ ∀ t ∈ T, t ≠ s → key (P s) < key (P t)

variable {P}

theorem realOracle_first {s p q : Fin n} : (realOracle P).first s p q = true ↔
    key (P s) < key (P p) ∧ key (P s) < key (P q) ∧ 0 < det3 (P s) (P p) (P q) := by
  simp [Oracle.first, realOracle, and_assoc]

theorem realOracle_next {s p q r : Fin n} : (realOracle P).next s p q r = true ↔
    key (P s) < key (P r) ∧ 0 < det3 (P p) (P q) (P r) ∧ 0 < det3 (P s) (P q) (P r) := by
  simp [Oracle.next, realOracle, and_assoc]

theorem det3_self_right (u w : ℝ × ℝ) : det3 u w w = 0 := by simp only [det3_eq]; ring

/-- The vertex list of a fan: above `s`, in angular order about `s`, all triples left turns. -/
theorem fan_props {s : Fin n} {m : ℕ} {L : List (Fin n)} (hL : L ∈ (realOracle P).fans s m) :
    L.length = m + 2 ∧ (∀ a ∈ L, key (P s) < key (P a)) ∧
      L.Pairwise (fun a b => 0 < det3 (P s) (P a) (P b)) ∧
      ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < L.length),
        0 < det3 (P L[i]) (P L[j]) (P L[k]) := by
  obtain ⟨p, q, t, rfl, ht, hf, hc⟩ := (realOracle P).mem_fans.1 hL
  rw [(realOracle P).nextChain_iff] at hc
  set L := p :: q :: t with hLdef
  have hlen : 2 ≤ L.length := by simp [hLdef]
  obtain ⟨hp, hq, hpq⟩ := realOracle_first.1 hf
  have hn := fun i h => realOracle_next.1 (hc i h)
  -- every vertex lies above `s`
  have hab : ∀ i (h : i < L.length), key (P s) < key (P L[i]) := by
    intro i h
    match i, h with
    | 0, _ => exact hp
    | 1, _ => exact hq
    | i + 2, h => exact (hn i h).1
  -- consecutive vertices are in angular order
  have hcons : ∀ i (h : i + 1 < L.length), 0 < det3 (P s) (P L[i]) (P L[i + 1]) := by
    intro i h
    match i, h with
    | 0, _ => exact hpq
    | i + 1, h => exact (hn i h).2.2
  have hang : ∀ i j (hij : i < j) (hj : j < L.length), 0 < det3 (P s) (P L[i]) (P L[j]) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
      · exact det3_trans (hab i (by omega)) (hab j (by omega)) (hab (j + 1) hj)
          (ih hij (by omega)) (hcons j hj)
      · exact hcons i hj
  have hpw : L.Pairwise (fun a b => 0 < det3 (P s) (P a) (P b)) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij => hang i j hij hj
  refine ⟨by simp [hLdef, ht], fun a ha => ?_, hpw, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact hab i hi
  -- all triples, from the consecutive ones (`five_point`, `IsMonoPath.all_triples`)
  intro i j k hij hjk hk
  let c : Fin L.length → Fin L.length → Fin L.length → Bool :=
    fun x y z => decide (0 < det3 (P L[x]) (P L[y]) (P L[z]))
  have hpath : IsMonoPath c true (List.finRange L.length) := by
    refine ⟨List.isChain_iff_pairwise.2 (List.pairwise_lt_finRange _), fun i hi => ?_⟩
    simp only [List.length_finRange] at hi
    simp only [c, List.getElem_finRange, Fin.cast_mk, decide_eq_true_eq]
    exact (hn i hi).2.1
  have hR : ∀ x y z w : Fin L.length, x < y → y < z → z < w → c x y z = true →
      c y z w = true → c x y w = true ∧ c x z w = true := by
    intro x y z w hxy hyz hzw h1 h2
    simp only [c, decide_eq_true_eq] at h1 h2 ⊢
    exact five_point (hang x y hxy y.2) (hang y z hyz z.2) (hang x z (hxy.trans hyz) z.2)
      (hang y w (hyz.trans hzw) w.2) (hang z w hzw w.2) h1 h2
  have := hpath.all_triples hR i j k hij hjk (by simpa using hk)
  simpa [c] using this

/-- The points of `s :: L` for a fan `L` are in convex position (all triples are left turns). -/
theorem convexIndependent_of_fan {s : Fin n} {m : ℕ} {L : List (Fin n)}
    (hL : L ∈ (realOracle P).fans s m) :
    ConvexIndependent ℝ (fun x : (insert s L.toFinset : Finset (Fin n)) => P x) := by
  obtain ⟨hlen, -, hpw, htri⟩ := fan_props hL
  set W := s :: L
  let q : ℕ → ℝ × ℝ := fun j => P (W.getD j s)
  have hq : ∀ j (h : j < L.length), q (j + 1) = P L[j] := fun j h => by
    simp [q, W, List.getD_eq_getElem?_getD, h]
  have hang := List.pairwise_iff_getElem.1 hpw
  have hall : ∀ i j k, i < j → j < k → k < L.length + 1 → 0 < det3 (q i) (q j) (q k) := by
    intro i j k hij hjk hk
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hq j (by omega), hq k (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hang j k (by omega) (by omega) (by omega)
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hq i (by omega)]
      exact htri i j k (by omega) (by omega) (by omega)
  have hidx : ∀ y ∈ insert s L.toFinset, ∃ j < L.length + 1, W.getD j s = y := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 hy)
      exact ⟨j + 1, by omega, by simp [W, List.getD_eq_getElem?_getD, hj]⟩
  refine convexIndependent_of_sep _ fun x => ?_
  obtain ⟨i, hi, hix⟩ := hidx x.1 x.2
  obtain ⟨C, hC, hxC, hyC⟩ := sep_of_triples q (by omega) hall hi
  have ex : q i = P x.1 := congrArg P hix
  rw [ex] at hxC
  refine ⟨C, hC, hxC, fun y hyx => ?_⟩
  obtain ⟨j, hj, hjy⟩ := hidx y.1 y.2
  have hji : j ≠ i := by
    rintro rfl; exact hyx (Subtype.ext (hjy.symm.trans hix))
  have ey : q j = P y.1 := congrArg P hjy
  rw [← ey]
  exact hyC j hj hji

/-- A fan with lowest vertex `s` gives a convex `(m + 3)`-set with lowest vertex `s`. -/
theorem fan_spec {s : Fin n} {m : ℕ} {L : List (Fin n)} (hL : L ∈ (realOracle P).fans s m) :
    (insert s L.toFinset).card = m + 3 ∧
      ConvexIndependent ℝ (fun x : (insert s L.toFinset : Finset (Fin n)) => P x) ∧
      IsLowest P s (insert s L.toFinset) := by
  obtain ⟨hlen, habove, hpw, -⟩ := fan_props hL
  have hnd : L.Nodup := hpw.imp fun {a b} h hab => by
    subst hab; rw [det3_self_right] at h; exact lt_irrefl _ h
  have hs : s ∉ L.toFinset := fun h => lt_irrefl _ (habove s (List.mem_toFinset.1 h))
  refine ⟨?_, convexIndependent_of_fan hL, mem_insert_self _ _, fun t ht hts => ?_⟩
  · rw [card_insert_of_notMem hs, List.toFinset_card_of_nodup hnd, hlen]
  · rcases mem_insert.1 ht with rfl | ht
    · exact absurd rfl hts
    · exact habove t (List.mem_toFinset.1 ht)

/-- In general position, every `(m + 3)`-set with lowest vertex `s` such that no point lies in
a triangle of three others comes from a fan. -/
theorem exists_fan_of_not_inTriangle (hP : Nondegenerate P) {s : Fin n} {m : ℕ}
    {T : Finset (Fin n)} (hcard : T.card = m + 3)
    (hT : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, ∀ l ∈ T, l ≠ i → l ≠ j → l ≠ k →
      ¬ InTriangle (P i) (P j) (P k) (P l))
    (hlow : IsLowest P s T) : ∃ L ∈ (realOracle P).fans s m, insert s L.toFinset = T := by
  obtain ⟨hsT, hlow⟩ := hlow
  set A := T.erase s
  have hAab : ∀ a ∈ A, key (P s) < key (P a) := fun a ha =>
    hlow a (mem_of_mem_erase ha) (ne_of_mem_erase ha)
  have hnd : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → det3 (P a) (P b) (P c) ≠ 0 :=
    fun a b c hab hac hbc h => hP a b c hab hac hbc (by simp [orient, h])
  obtain ⟨L, hpw, hnodup, hLA⟩ := exists_sorted (fun a b => 0 < det3 (P s) (P a) (P b)) A
    (fun a ha b hb hab => by
      rcases (hnd s a b (ne_of_mem_erase ha).symm (ne_of_mem_erase hb).symm hab).lt_or_gt with
        h | h
      · right
        have : det3 (P s) (P b) (P a) = -det3 (P s) (P a) (P b) := det3_swap23 _ _ _
        rw [this]; linarith
      · exact Or.inl h)
    (fun a ha b hb c hc => det3_trans (hAab a ha) (hAab b hb) (hAab c hc))
  have hmemL : ∀ a, a ∈ L ↔ a ∈ A := fun a => by rw [← hLA, List.mem_toFinset]
  have hlen : L.length = m + 2 := by
    rw [← List.toFinset_card_of_nodup hnodup, hLA, card_erase_of_mem hsT, hcard]; rfl
  have hang := List.pairwise_iff_getElem.1 hpw
  have hLT : ∀ i (h : i < L.length), L[i] ∈ T := fun i h =>
    mem_of_mem_erase ((hmemL _).1 (List.getElem_mem h))
  have hLs : ∀ i (h : i < L.length), L[i] ≠ s := fun i h =>
    ne_of_mem_erase ((hmemL _).1 (List.getElem_mem h))
  have hLab : ∀ i (h : i < L.length), key (P s) < key (P L[i]) := fun i h =>
    hAab _ ((hmemL _).1 (List.getElem_mem h))
  have hLne : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] ≠ L[j] :=
    fun i j hi hj hij h => by
      have := hang i j hi hj hij; rw [h, det3_self_right] at this; exact lt_irrefl _ this
  refine ⟨L, ?_, by rw [hLA, insert_erase hsT]⟩
  obtain ⟨p, q, t, rfl⟩ : ∃ p q t, L = p :: q :: t := by
    match L, hlen with
    | p :: q :: t, _ => exact ⟨p, q, t, rfl⟩
  refine (realOracle P).mem_fans.2 ⟨p, q, t, rfl, by simpa using hlen, ?_, ?_⟩
  · exact realOracle_first.2 ⟨hLab 0 (by simp), hLab 1 (by simp), hang 0 1 (by simp) (by simp)
      (by omega)⟩
  rw [(realOracle P).nextChain_iff]
  intro i hi
  refine realOracle_next.2 ⟨hLab _ hi, ?_, hang (i + 1) (i + 2) (by omega) hi (by omega)⟩
  have h0 := hLne i (i + 1) (by omega) (by omega) (by omega)
  have h1 := hLne (i + 1) (i + 2) (by omega) hi (by omega)
  have h2 := hLne i (i + 2) (by omega) hi (by omega)
  exact pos_of_not_inTriangle (hT s hsT _ (hLT i (by omega)) _ (hLT (i + 2) hi) _
      (hLT (i + 1) (by omega)) (hLs (i + 1) (by omega)) (Ne.symm h0) h1)
    (hang i (i + 1) (by omega) (by omega) (by omega))
    (hang (i + 1) (i + 2) (by omega) hi (by omega))
    (hang i (i + 2) (by omega) hi (by omega)) (hnd _ _ _ h0 h2 h1)

/-- In general position, every convex `(m + 3)`-set with lowest vertex `s` comes from a fan. -/
theorem exists_fan (hP : Nondegenerate P) {s : Fin n} {m : ℕ} {T : Finset (Fin n)}
    (hcard : T.card = m + 3) (hT : ConvexIndependent ℝ (fun x : T => P x))
    (hlow : IsLowest P s T) : ∃ L ∈ (realOracle P).fans s m, insert s L.toFinset = T :=
  exists_fan_of_not_inTriangle hP hcard (fun i hi j hj k hk l hl hli hlj hlk =>
    not_inTriangle_of_convexIndependent hT (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (k := ⟨k, hk⟩)
      (m := ⟨l, hl⟩) (fun h => hli (congrArg Subtype.val h))
      (fun h => hlj (congrArg Subtype.val h)) (fun h => hlk (congrArg Subtype.val h))) hlow

/-- A fan is determined by its vertex set. -/
theorem fan_inj {s : Fin n} {m : ℕ} {L₁ L₂ : List (Fin n)} (h₁ : L₁ ∈ (realOracle P).fans s m)
    (h₂ : L₂ ∈ (realOracle P).fans s m) (h : insert s L₁.toFinset = insert s L₂.toFinset) :
    L₁ = L₂ := by
  obtain ⟨-, ha₁, hp₁, -⟩ := fan_props h₁
  obtain ⟨-, ha₂, hp₂, -⟩ := fan_props h₂
  refine eq_of_pairwise _ (fun a b h h' => ?_) hp₁ hp₂ ?_
  · have : det3 (P s) (P b) (P a) = -det3 (P s) (P a) (P b) := det3_swap23 _ _ _
    linarith
  · have hs₁ : s ∉ L₁.toFinset := fun h => lt_irrefl _ (ha₁ s (List.mem_toFinset.1 h))
    have hs₂ : s ∉ L₂.toFinset := fun h => lt_irrefl _ (ha₂ s (List.mem_toFinset.1 h))
    rw [← erase_insert hs₁, ← erase_insert hs₂]
    exact congrArg (·.erase s) h

open Classical in
/-- For each lowest vertex `s`, the fans are in bijection with the convex `(m + 3)`-sets with
lowest vertex `s`. -/
theorem card_fans (hP : Nondegenerate P) (s : Fin n) (m : ℕ) :
    ((realOracle P).fans s m).card = (univ.filter fun T : Finset (Fin n) => T.card = m + 3 ∧
      ConvexIndependent ℝ (fun x : T => P x) ∧ IsLowest P s T).card := by
  refine card_bij (fun L _ => insert s L.toFinset) (fun L hL => by simpa using fan_spec hL)
    (fun L₁ h₁ L₂ h₂ h => fan_inj h₁ h₂ h) (fun T hT => ?_)
  simp only [mem_filter, mem_univ, true_and] at hT
  obtain ⟨L, hL, rfl⟩ := exists_fan hP hT.1 hT.2.1 hT.2.2
  exact ⟨L, hL, rfl⟩

/-- Every nonempty set of pairwise distinct points has a unique lowest point. -/
theorem existsUnique_lowest {T : Finset (Fin n)} (hT : T.Nonempty)
    (hinj : ∀ a ∈ T, ∀ b ∈ T, P a = P b → a = b) : ∃! s, IsLowest P s T := by
  obtain ⟨s, hs, hmin⟩ := exists_min_image T (fun t => key (P t)) hT
  refine ⟨s, ⟨hs, fun t ht hts => lt_of_le_of_ne (hmin t ht) fun h => hts ?_⟩, ?_⟩
  · exact (hinj s hs t ht (key_injective h)).symm
  · rintro s' ⟨hs', hlow'⟩
    by_contra hne
    exact lt_asymm (hlow' s hs (Ne.symm hne)) (lt_of_le_of_ne (hmin s' hs')
      fun h => hne (hinj s hs s' hs' (key_injective h)).symm)

open Classical in
/-- Counting sets by their lowest point. -/
theorem card_eq_sum_lowest (Q : Finset (Fin n) → Prop) [DecidablePred Q]
    (hQ : ∀ T, Q T → 3 ≤ T.card ∧ ConvexIndependent ℝ (fun x : T => P x)) :
    (univ.filter Q).card = ∑ s, (univ.filter fun T => Q T ∧ IsLowest P s T).card := by
  have e : ∀ s, (univ.filter fun T => Q T ∧ IsLowest P s T) = (univ.filter Q).filter
      (IsLowest P s) := fun s => by ext T; simp
  calc (univ.filter Q).card = ∑ T ∈ univ.filter Q, 1 := card_eq_sum_ones _
    _ = ∑ T ∈ univ.filter Q, ∑ s, if IsLowest P s T then 1 else 0 := by
      refine sum_congr rfl fun T hT => ?_
      simp only [mem_filter, mem_univ, true_and] at hT
      have hT := hQ T hT
      have hne : T.Nonempty := card_pos.1 (by omega)
      obtain ⟨s, hs, huniq⟩ := existsUnique_lowest hne fun a ha b hb h =>
        congrArg Subtype.val (hT.2.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
      rw [← card_filter, eq_comm, card_eq_one]
      exact ⟨s, eq_singleton_iff_unique_mem.2 ⟨by simpa using hs,
        fun t ht => huniq t (by simpa using ht)⟩⟩
    _ = ∑ s, ∑ T ∈ univ.filter Q, if IsLowest P s T then 1 else 0 := sum_comm
    _ = _ := by simp only [e, card_filter]

open Classical in
/-- **Correctness of the algorithm** (Mitchell–Rote–Sundaram–Woeginger, Section 3): for points in
general position and `3 ≤ k`, `count k` is the number of `k`-subsets in convex position. -/
theorem count_eq_card (hP : Nondegenerate P) {k : ℕ} (hk : 3 ≤ k) :
    (realOracle P).count k = (univ.filter fun T : Finset (Fin n) => T.card = k ∧
      ConvexIndependent ℝ (fun x : T => P x)).card := by
  rw [(realOracle P).count_eq]
  refine Eq.trans ?_ (card_eq_sum_lowest (fun T : Finset (Fin n) => T.card = k ∧
    ConvexIndependent ℝ (fun x : T => P x)) fun T hT => ⟨by omega, hT.2⟩).symm
  refine sum_congr rfl fun s _ => ?_
  rw [card_fans hP]
  congr 1; ext T
  simp only [mem_filter, mem_univ, true_and, and_assoc, show k - 3 + 3 = k by omega]

end ConvexCount
