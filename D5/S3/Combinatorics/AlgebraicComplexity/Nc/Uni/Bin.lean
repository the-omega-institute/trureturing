/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Uni/Bin
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Uni/Bin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Uni.Bin. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Uni/Bin.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import OmegaMath.Data.BitWord

set_option autoImplicit false

namespace Nc.Uni

export Omega.BitWord (bv bv_lt bv_inj bin length_bin bv_bin bin_bv bv_append bv_false bv_true
  bv_succ exists_cut)

theorem cut_unique {u u' : List Bool} {k k' : ℕ}
    (h : u ++ false :: List.replicate k true = u' ++ false :: List.replicate k' true) : u = u' ∧ k = k' :=
  Omega.BitWord.cut_unique h

end Nc.Uni
