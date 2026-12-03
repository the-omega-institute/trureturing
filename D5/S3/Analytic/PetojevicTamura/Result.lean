/- GID: D5/S3/Analytic/PetojevicTamura/Result
   generality: G
   mirror-B: D5/B/S3/Analytic/PetojevicTamura/Result
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Petojević–Tamura Problem 14.4. -/

-- Petojević–Tamura, arXiv:2611.39424v1, Theorem 12.53 and Problem 14.4.
-- SelbergPort.re_half applies the frozen D5.S3.Zeros.GRH riemannHypothesis
-- to the open-strip nontrivial zeta zeros. The critical line is Re ρ = 1/2.
import D5.S3.Zeros.GRH
import D5.S3.Analytic.PetojevicTamura.Conditional

namespace PetojevicTamura

open Filter
open scoped symmDiff Topology

theorem problem144Original :
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ G : Set ℕ+,
        (∃ h : (G ∆ (T ⁻¹' G)).Finite, h.toFinset.sup (fun n => (n : ℕ)) ≤ K) →
          discrepancy G x < ε :=
  problem144ExpandedOfRH riemannHypothesis

theorem problem144OriginalSupremum (K : ℕ) :
    Tendsto (fun x : ℝ =>
      sSup {d : ℝ | ∃ G : Set ℕ+,
        (∃ h : (G ∆ (T ⁻¹' G)).Finite, h.toFinset.sup (fun n => (n : ℕ)) ≤ K) ∧
        d = discrepancy G x}) atTop (𝓝 0) :=
  problem144Supremum problem144Original K

end PetojevicTamura
