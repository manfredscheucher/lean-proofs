/-
Copyright (c) 2026 Manfred Scheucher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manfred Scheucher
-/
import Incidence.SpannedLines

/-!
# Incidences of points and lines

* `SpannedLines`: `n` points not all on a line span at least `n` lines (de Bruijn–Erdős, Felsner
  Thm 5.10, via Mathlib's `Configuration.HasLines.card_le`), and the lower bound
  `s (n - s) - C(s, 2) + 1` for point sets with a line through `n - s` points (Felsner Lemma 5.12).
-/
