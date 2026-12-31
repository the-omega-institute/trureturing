/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/SupportedCoefficients
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite supported_coefficients_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/SupportedCoefficients.supported_coefficients_checked
   digest: Exact supported_coefficients_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.SmokeQuarticIntCompatibility

/- Generated proof source. Elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

/-- Existing integer-scaling soundness consumes the closed row certificates. -/
theorem supported_coefficients_checked (p q : Pair)
    (hpq : directData.pairXor p = directData.pairXor q) :
    directData.CoefficientIdentity p q := by
  obtain ⟨k,hk⟩ := supported_row_coverage p q hpq
  exact checkIntRowColumns_sound integerGrams directData
    common_integer_Grams_compatible p _ (integer_rows_checked p) k q hk

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
