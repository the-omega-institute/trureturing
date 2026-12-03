/- GID: D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Prod
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AlgebraicComplexity/Nc/Cat/Prod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact algebraic circuit lower bounds, upstream Nc.Cat.Prod. -/

-- Ported from https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cat/Prod.lean
-- Modified for host imports and Lean 4.35. License and NOTICE: docs/reports/licenses/anthropic-vp-vnp/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cat.Core

set_option autoImplicit false

/-!
# The metric of a finite ℓ²-product
-/

namespace Cat

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

theorem piLp_dist_sq (f g : PiLp 2 X) : dist f g ^ 2 = ∑ i, dist (f i) (g i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

end Cat
