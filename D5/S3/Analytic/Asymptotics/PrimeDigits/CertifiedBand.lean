/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/CertifiedBand
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit two-scale prime leading-digit band for every real cutoff at least ten to the nineteenth. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.ConditionalBand
import D5.S3.Zeros.GRH
import D5.S3.Weil.Mertens.Cryptids.Schoenfeld

namespace Hyman

/-- Hyman, arXiv:2612.00674v1, §6.1 Open Problem 1, with the explicit constant 4. -/
theorem strict_band {N : ℝ} (hN : (10 : ℝ)^19 ≤ N) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    |primeLeading d N / (Nat.primeCounting ⌊N⌋₊ : ℝ) -
      P d (η N) - Φ d (η N) / (K N : ℝ)| < 4 / (K N : ℝ)^2 := by
  have supplier : PsiEstimate := by
    intro x hx
    exact ConjectureMachines.Semantics.Riemann.abs_psi_sub_self_le_seven_eighths_of_five_thousand_le
      riemannHypothesis hx
  exact strict_band_of_psiEstimate supplier hN hd hd'

end Hyman
