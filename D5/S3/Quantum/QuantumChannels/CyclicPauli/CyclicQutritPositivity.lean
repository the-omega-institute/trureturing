/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPositivity
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritPositivity
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: The sharp negative and nonnegative ray bounds give the closed signed qutrit positivity interval. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicPositiveQutritPositivity
import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicNegativeQutritPositivity

/-! The closed signed interval for qutrit amplification of the calibrated cyclic map. -/

set_option autoImplicit false
open scoped ComplexOrder

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

private theorem neg_negativeQutritCutoff :
    -negativeQutritCutoff = (Real.sqrt 2 - 2) / 4 := by
  unfold negativeQutritCutoff
  ring

/-- Qutrit amplification of the calibrated map preserves every PSD input
exactly on this closed interval. -/
theorem cyclic_qutrit_amplification_signed_iff (t : ℝ) :
    (∀ M, M.PosSemidef → (amplify 3 true t M).PosSemidef) ↔
      (Real.sqrt 2 - 2) / 4 ≤ t ∧ t ≤ (7 - Real.sqrt 33) / 8 := by
  have hLeft : (Real.sqrt 2 - 2) / 4 ≤ 0 := by
    have hs : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hRight : 0 ≤ (7 - Real.sqrt 33) / 8 := by
    have hs : Real.sqrt 33 < 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  by_cases ht : 0 ≤ t
  · rw [positive_qutrit_amplification_iff t ht, and_iff_right (hLeft.trans ht)]
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have hneg := negative_qutrit_amplification_iff true (-t) (neg_nonneg.mpr ht')
    rw [neg_neg, neg_le, neg_negativeQutritCutoff] at hneg
    rw [hneg, and_iff_left (ht'.trans hRight)]

/-- At each signed endpoint a Frobenius-unit rank-three test has zero Choi pairing. -/
theorem cyclic_qutrit_endpoint_witnesses :
    (∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi true ((Real.sqrt 2 - 2) / 4)) A = 0) ∧
    (∃ A : Matrix Site Site ℂ, A.rank = 3 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi true ((7 - Real.sqrt 33) / 8)) A = 0) := by
  exact ⟨by simpa only [neg_negativeQutritCutoff] using
      negative_qutrit_choi_witness_at_cutoff true,
    positiveQutritEndpoint_at_cutoff⟩

end D5.S3.Quantum.QuantumChannels.CyclicPauli
