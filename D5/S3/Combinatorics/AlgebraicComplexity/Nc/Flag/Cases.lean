/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Cases
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Cases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Flag.Cases. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Flag/Cases.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Price.Basic

set_option autoImplicit false

/-!
# The flat case, in the form in which the later sections use it
-/

namespace Nc.Flag

open Nc.Price

/-- The flat case: all finite families of points of Euclidean spaces, with their distances, are prices. -/
def CaseOne (K : Type) [Field K] : Prop :=
  ∀ (k : ℕ) (V : Type) [Finite V] (E : V → EuclideanSpace ℝ (Fin k)),
    IsPrice K fun a b => dist (E a) (E b)

end Nc.Flag
