/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Plus/Interface
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Plus/Interface
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Plus.Interface. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Plus/Interface.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

set_option autoImplicit false

/-!
# Units with one holder in a group
-/

namespace Nc.Plus

/-- The unit has exactly one holder in the group `g`. -/
def OneIn {A mm : ℕ} {U : Type} (h0 h1 : U → Fin A) (a : Fin A → Fin mm) (g : Fin mm) (id : U) : Prop :=
  (a (h0 id) = g ∧ a (h1 id) ≠ g) ∨ (a (h0 id) ≠ g ∧ a (h1 id) = g)

instance {A mm : ℕ} {U : Type} (h0 h1 : U → Fin A) (a : Fin A → Fin mm) (g : Fin mm) (id : U) :
    Decidable (OneIn h0 h1 a g id) := by unfold OneIn; infer_instance

end Nc.Plus
