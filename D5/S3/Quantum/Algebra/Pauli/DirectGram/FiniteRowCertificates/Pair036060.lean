import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Pair036060.Column0951
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Pair036060.Column1713
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Pair036060.Column1806

/-! One source-only non-diagonal row pilot. No successful kernel build is claimed. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open Pair036060Data

theorem pair036060_integer_row_checked :
    checkIntSupportedRow integerGrams directData pilotPair = true := by
  unfold checkIntSupportedRow
  rw [pilot_columns, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact pilot_column0951
  · exact pilot_column1713
  · exact pilot_column1806

theorem pair036060_original_integerRowAt :
    integerRowAt 36 60 = true := by
  exact integerRowAt_of_checked 36 60 (by decide) pair036060_integer_row_checked

theorem pair036060_original_pairCoverageAt :
    pairCoverageAt 36 60 = true := by
  exact pairCoverageAt_of_checked 36 60 (by decide) pilot_coverage

theorem pair036060_rational_consumer
    (hcompatible : integerGrams.Compatible directData)
    (q : Pair) (k : Fin directData.holoPairsByXor[directData.pairXor pilotPair]!.size)
    (hq : directData.decodePair
      (directData.holoPairsByXor[directData.pairXor pilotPair]!)[k.val]! = some q) :
    directData.CoefficientIdentity pilotPair q := by
  exact checkIntRowColumns_sound integerGrams directData hcompatible
    pilotPair _ pair036060_integer_row_checked k q hq

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
