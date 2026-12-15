/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Refine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Tape/Refine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Tape.Refine. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Tape/Refine.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import OmegaMath.Combinatorics.WordRefinement

set_option autoImplicit false

/-!
# Common refinement of two factorisations of a word

Two sequences of words have the same concatenation if and only if there is a matrix of words with staircase
support whose rows concatenate to the first sequence and whose columns concatenate to the second; the matrix
is unique.
-/

namespace Nc

variable {Γ : Type*} {K : ℕ}

export Omega.WordRefinement (cat cat_succ cat_eq_nil Stair IsRef)

namespace IsRef
export Omega.WordRefinement.IsRef (stair row col cat_eq unique)
end IsRef

/-- Equal concatenations have a common staircase refinement. -/
theorem IsRef.exists {A B : Fin K → List Γ} (h : cat A = cat B) : ∃ X, IsRef A B X :=
  Omega.WordRefinement.IsRef.exists h

end Nc
