/- GID: D5/S3/Analytic/PetojevicTamura/Conditional
   generality: G
   mirror-B: D5/B/S3/Analytic/PetojevicTamura/Conditional
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform finite-defect comparison with an explicit critical-line input. -/

-- Mathematical comparison: Petojević–Tamura, arXiv:2611.39424v1, Theorem 12.53.
-- The discrete Selberg estimate is adapted from Steve Hubbard, GoldbachLean, Apache-2.0,
-- 05fe86a4649a4bb2728244a8805ec6bbc822d250, AdditiveBlocksB.lean, selberg_sum_b.
-- Its exact local specification is SelbergSumBound in Dynamics/CollatzWindowMeanSquare.
import D5.S3.Analytic.PetojevicTamura.Comparison
import D5.S3.Analytic.PetojevicTamura.Contour.SelbergLeftFormula
import D5.S3.Analytic.PetojevicTamura.Selberg.ActualZeroBounds
import D5.S3.Analytic.PetojevicTamura.Selberg.SelbergEnd

namespace PetojevicTamura

open scoped symmDiff

theorem problem144ExpandedOfRH (rh : RiemannHypothesis) :
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ G : Set ℕ+,
        (∃ h : (G ∆ (T ⁻¹' G)).Finite, h.toFinset.sup (fun n => (n : ℕ)) ≤ K) →
          discrepancy G x < ε :=
  uniformComparison_of_selberg
    (SelbergPort.selbergSumBound_of_finiteZeroBounds rh SelbergPort.actualZeroHeadCount
      SelbergPort.finiteZeroMeanBound SelbergPort.leftLineDecay SelbergPort.leftLineFormula)

end PetojevicTamura
