/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Plus/UnitBits
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Plus/UnitBits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Plus.UnitBits. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Plus/UnitBits.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cut.Units
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Tape.Refine

set_option autoImplicit false

/-!
# The bits of a unit
-/

namespace Nc

/-- The bits of a unit. -/
def uwBits {ub : ℕ} : UW ub → List Bool
  | none => []
  | some w => List.ofFn w

end Nc
