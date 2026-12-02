/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Num
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Flag/Num
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Flag.Num. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Flag/Num.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Flag.Rank

set_option autoImplicit false

/-!
# The choice of the size of the windows
-/

open Finset Filter Topology

namespace Nc.Flag

theorem exists_log_large {ρ ε : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hε : 0 < ε) :
    ∃ L0 : ℕ, ∀ L ≥ L0, ((L : ℝ) + 1) ^ 4 * ρ ^ L ≤ ε := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := ρ) (by rw [abs_of_pos h0]; exact h1)
  have h2 := (h.eventually (gt_mem_nhds (show (0 : ℝ) < ε * ρ by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N, fun L hL => ?_⟩
  have h3 := hN (L + 1) (by omega)
  push_cast at h3
  have h4 : ((L : ℝ) + 1) ^ 4 * ρ ^ L * ρ < ε * ρ := by
    calc _ = ((L : ℝ) + 1) ^ 4 * ρ ^ (L + 1) := by rw [pow_succ]; ring
      _ < _ := h3
  exact (lt_of_mul_lt_mul_right h4 h0.le).le

end Nc.Flag
