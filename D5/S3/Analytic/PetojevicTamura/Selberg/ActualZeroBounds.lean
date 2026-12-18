/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/ActualZeroBounds
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual zero head count and finite Gaussian mean. -/

-- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
-- SPDX-License-Identifier: Apache-2.0
-- Modified port from https://github.com/anthropics/zeta-23-lean/blob/3635e74826a4c1fcece7d1cd2b6fa75e43a00510/Zeta23/Tail.lean
-- LocalCount.ofWindowCount via D5/S3/Weil/ZetaTail/Tail.lean.
-- Specialized to the actual zero configuration with the finite-window inequality exposed directly.
-- License and notice: docs/reports/third-party/zeta-23-lean/.
import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergGaussianMean
import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergZeroBridges
import D5.S3.Weil.ZetaRvm.LocalCount

namespace PetojevicTamura.SelbergPort

open Finset

/-- Finite-window form of the repository's local zero count.
The subset argument follows `Zeta23.Tail.LocalCount.ofWindowCount` in
`D5/S3/Weil/ZetaTail/Tail.lean` at 58ef3c7bba834ebbe82fef361962342be169b9cb.
That code is ported from Anthropic, PBC's zeta-23-lean at
3635e74826a4c1fcece7d1cd2b6fa75e43a00510 (Apache-2.0). This adaptation
specializes to `zetaZeroConfig` and exposes the finite-window inequality directly. -/
private theorem zetaFiniteWindow_bound {A : ℝ}
    (hcount : ∀ t : ℝ, (Zeta23.zetaZeroConfig.N t (t + 1) : ℝ) ≤ A * Real.log (|t| + 3)) :
    ∀ t : ℝ, ∀ s : Finset NZs,
      (∀ ρ ∈ s, t < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ t + 1) →
      (∑ ρ ∈ s, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤
        A * Real.log (|t| + 3) := by
  classical
  intro t s hs
  let Z := Zeta23.zetaZeroConfig
  change (∑ ρ ∈ (s : Finset Z.carrier), (Z.mult ρ : ℝ)) ≤ _
  refine le_trans ?_ (hcount t)
  change (∑ ρ ∈ (s : Finset Z.carrier), (Z.mult ρ : ℝ)) ≤ (Z.N t (t + 1) : ℝ)
  have hfin : (Z.window t (t + 1)).Finite := Z.finite_window t (t + 1)
  unfold Zeta23.ZeroConfig.N
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : s.map (Function.Embedding.subtype _) ⊆ hfin.toFinset := by
    intro x hx
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.2, hs ρ hρ⟩
  have h := Finset.sum_le_sum_of_subset (f := Z.mult) hsub
  rw [Finset.sum_map] at h
  exact_mod_cast h

/-- The Selberg finite Gaussian mean bound supplied by the repository's zeta zero count. -/
theorem finiteZeroMeanBound : FiniteZeroMeanBound := by
  obtain ⟨A, hA, hcount⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  exact finiteZeroMeanBound_of_localWindows hA (zetaFiniteWindow_bound hcount)

/-- The actual zero head count supplied by the same finite-window bound. -/
theorem actualZeroHeadCount : ZeroHeadCount := by
  obtain ⟨A, hA, hcount⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  exact zeroHeadCount_of_localWindows hA (zetaFiniteWindow_bound hcount)

end PetojevicTamura.SelbergPort
