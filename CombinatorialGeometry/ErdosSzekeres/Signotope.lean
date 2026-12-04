/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import ErdosSzekeres.CupCap
import Pca.Great.SigDefs

/-!
# Erdős–Szekeres for 3-signotopes

A 3-signotope `σ` (`Pca.Great.Sig.IsSig`; equivalently a simple pseudoline arrangement with a
marked unbounded cell, or an abstract order type with the points sorted by `x`) colours the
triples by `c x y z = σ {x, y, z}`. Cups and caps are its monotone paths of colour `true` and
`false` (`ErdosSzekeres.IsMonoPath`).

* `sig_rule`: the signotope axiom on `x < y < z < w` gives `σ(xyz) = σ(yzw) = b ⇒ σ(xyw) = σ(xzw) = b`
  (the sequence `σ(yzw), σ(xzw), σ(xyw), σ(xyz)` changes its sign at most once).
* `IsMonoPath.sig_all_triples`: on a cup (cap) all triples are `+` (`-`).
* `erdosSzekeres_sig`: every 3-signotope on more than `C(2n-4, n-2)` elements has `n` elements on
  which it is constant (in pseudoline language: a cyclic subarrangement of `n` pseudolines), by the
  cup–cap theorem (Erdős–Szekeres 1935; for signotopes / colourings of triples see
  Fox-Pach-Sudakov-Suk 2012, https://arxiv.org/abs/1105.2097, Theorem 1.1).
-/

namespace ErdosSzekeres

open Pca.Great.Sig

variable {N : ℕ} {σ : Finset (Fin N) → Bool}

lemma amoc_ends (a b c d : Bool) (h : AtMostOneChange [a, b, c, d]) (had : a = d) :
    b = a ∧ c = a := by
  revert h had; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The signotope axiom as a rule on triples. -/
theorem sig_rule (hσ : IsSig σ) {b : Bool} (x y z w : Fin N) (hxy : x < y) (hyz : y < z)
    (hzw : z < w) (h1 : σ {x, y, z} = b) (h2 : σ {y, z, w} = b) :
    σ {x, y, w} = b ∧ σ {x, z, w} = b := by
  obtain ⟨e1, e2⟩ := amoc_ends _ _ _ _ (hσ x y z w hxy hyz hzw) (h2.trans h1.symm)
  exact ⟨e2.trans h2, e1.trans h2⟩

/-- On a monotone path of a 3-signotope all triples have the colour of the path. -/
theorem IsMonoPath.sig_all_triples (hσ : IsSig σ) {b : Bool} {p : List (Fin N)}
    (h : IsMonoPath (fun x y z => σ {x, y, z}) b p) :
    ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < p.length), σ {p[i], p[j], p[k]} = b :=
  h.all_triples (fun x y z w hxy hyz hzw h1 h2 => sig_rule hσ x y z w hxy hyz hzw h1 h2)

/-- **Erdős–Szekeres for 3-signotopes**: a 3-signotope on more than `C(2n-4, n-2)` elements
(`n ≥ 2`) is constant on the 3-subsets of some `n` elements. -/
theorem erdosSzekeres_sig {n : ℕ} (hσ : IsSig σ) (hn : 2 ≤ n)
    (hN : (2 * n - 4).choose (n - 2) < N) :
    ∃ (p : List (Fin N)) (b : Bool), p.length = n ∧ p.IsChain (· < ·) ∧
      ∀ i j k (hij : i < j) (hjk : j < k) (hk : k < p.length), σ {p[i], p[j], p[k]} = b := by
  rcases cupCap_fin (fun x y z => σ {x, y, z}) hn hn (by rwa [show n + n - 4 = 2 * n - 4 by omega])
    with ⟨p, hp, hlen⟩ | ⟨p, hp, hlen⟩
  · exact ⟨p, true, hlen, hp.1, hp.sig_all_triples hσ⟩
  · exact ⟨p, false, hlen, hp.1, hp.sig_all_triples hσ⟩

end ErdosSzekeres
