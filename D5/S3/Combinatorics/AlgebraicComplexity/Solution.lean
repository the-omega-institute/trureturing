/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Solution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Solution
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Solution. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Solution.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Statement
import D5.S3.Combinatorics.AlgebraicComplexity.Paper.Fields

set_option autoImplicit false

/-!
# Proofs of the statements, each from the theorem of the paper with that statement
-/

namespace Solution

open Statement

universe u

/-- The classes of the statement are those of the proof. -/
def toNc {F : Type u} [CommSemiring F] (f : Family F) : Nc.Family F := { X := f.vars, fin := f.fin, poly := f.poly }

/-- And conversely. -/
def ofNc {F : Type u} [CommSemiring F] (f : Nc.Family F) : Family F := { vars := f.X, fin := f.fin, poly := f.poly }

/-- The main theorem (Theorem thm:allfields). -/
theorem mainTheorem : MainTheorem.{u} := by
  obtain ⟨c, hc, h⟩ := Paper.thm_allfields.{u}
  refine ⟨c, hc, fun p => ?_⟩
  by_cases hp : p = 0 ∨ p.Prime
  · exact h p hp
  · exact ⟨0, fun F _ _ => absurd (CharP.char_is_prime_or_zero F p).symm hp⟩

/-- VP is a proper subset of VNP over every field (Corollary cor:allclasses). -/
theorem separation : Separation.{u} := fun F _ =>
  ⟨fun f hf => ((Paper.cor_allclasses F).1 (hf : toNc f ∈ Nc.VP F) : toNc f ∈ Nc.VNP F),
    fun h => (Paper.cor_allclasses F).2 fun g hg => (h (a := ofNc g) hg : ofNc g ∈ VP F)⟩

end Solution
