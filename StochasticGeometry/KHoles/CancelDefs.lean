/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import KHoles.ChordDefs
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Complex.Basic

/-!
# Cancellation of the perimeter terms: shared definitions

Definitions for the formalisation of the remark on the cancellation of the perimeter terms of the
follow-up paper on holes in random point sets (in preparation).

* `Ilen K θ = |I_θ|`, the length of the support `I_θ = {s | c_θ(s) > 0}` of the chord function;
* `perim K`, the perimeter of `K`: the one-dimensional Hausdorff measure of the frontier of `K`,
  measured in the Euclidean metric. The norm on `ℝ × ℝ` is the sup norm, so the frontier is
  transported to `ℂ` (Euclidean) by `Complex.equivRealProd.symm` first.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KHoles

/-- `|I_θ|`: the length of `{s | c_θ(s) > 0}`. -/
noncomputable def Ilen (K : Set (ℝ × ℝ)) (θ : ℝ) : ℝ :=
  (volume {s | 0 < chord K θ s}).toReal

/-- The perimeter `per(K) = H¹(∂K)` (Euclidean one-dimensional Hausdorff measure). -/
noncomputable def perim (K : Set (ℝ × ℝ)) : ℝ :=
  (μH[1] (Complex.equivRealProd.symm '' frontier K)).toReal

end KHoles
