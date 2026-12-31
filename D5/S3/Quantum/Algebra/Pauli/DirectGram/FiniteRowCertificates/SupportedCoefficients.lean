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
