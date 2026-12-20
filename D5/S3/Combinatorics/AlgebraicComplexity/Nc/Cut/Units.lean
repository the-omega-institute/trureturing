/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Units
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Cut/Units
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Cut.Units. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cut/Units.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import OmegaMath.Data.BitUnits

set_option autoImplicit false

namespace Nc

export Omega.BitUnits (UW ucount uword unitsOf unitsOf_inj unitsOf_eq_none bitsOf length_bitsOf)

variable {Γ : Type*} {c : ℕ}

theorem bitsOf_inj {cb : Γ → Fin c → Bool} (hcb : Function.Injective cb) (hc : 0 < c) {X X' : List Γ}
    (h : bitsOf cb X = bitsOf cb X') : X = X' :=
  Omega.BitUnits.bitsOf_inj hcb hc h

end Nc
