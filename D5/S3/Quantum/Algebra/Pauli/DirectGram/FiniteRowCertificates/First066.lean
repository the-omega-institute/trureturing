/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst066 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First066.rowsFirst066
   digest: Exact rowsFirst066 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns000To006
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns007To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns014To020
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns021To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns028To034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns035To041
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns042To048
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns049To055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns056To062
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Columns063To066

/-! Source-only modular First066 proposal. Elaboration and kernel checking
have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open First066Data
private theorem first066_checked :
    checkIntSupportedRow integerGrams directData (first066Pair 66) = true := by
  unfold checkIntSupportedRow
  rw [first066_columns]
  rw [row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact first066_column000
  · exact first066_column001
  · exact first066_column002
  · exact first066_column003
  · exact first066_column004
  · exact first066_column005
  · exact first066_column006
  · exact first066_column007
  · exact first066_column008
  · exact first066_column009
  · exact first066_column010
  · exact first066_column011
  · exact first066_column012
  · exact first066_column013
  · exact first066_column014
  · exact first066_column015
  · exact first066_column016
  · exact first066_column017
  · exact first066_column018
  · exact first066_column019
  · exact first066_column020
  · exact first066_column021
  · exact first066_column022
  · exact first066_column023
  · exact first066_column024
  · exact first066_column025
  · exact first066_column026
  · exact first066_column027
  · exact first066_column028
  · exact first066_column029
  · exact first066_column030
  · exact first066_column031
  · exact first066_column032
  · exact first066_column033
  · exact first066_column034
  · exact first066_column035
  · exact first066_column036
  · exact first066_column037
  · exact first066_column038
  · exact first066_column039
  · exact first066_column040
  · exact first066_column041
  · exact first066_column042
  · exact first066_column043
  · exact first066_column044
  · exact first066_column045
  · exact first066_column046
  · exact first066_column047
  · exact first066_column048
  · exact first066_column049
  · exact first066_column050
  · exact first066_column051
  · exact first066_column052
  · exact first066_column053
  · exact first066_column054
  · exact first066_column055
  · exact first066_column056
  · exact first066_column057
  · exact first066_column058
  · exact first066_column059
  · exact first066_column060
  · exact first066_column061
  · exact first066_column062
  · exact first066_column063
  · exact first066_column064
  · exact first066_column065
  · exact first066_column066

theorem row_a066_c066 : integerRowAt 66 66 = true :=
  integerRowAt_of_checked 66 66 (by decide) first066_checked

theorem coverage_a066_c066 : pairCoverageAt 66 66 = true :=
  pairCoverageAt_of_checked 66 66 (by decide) first066_coverage

theorem rowsAt066 (c : CoeffIndex) : integerRowAt 66 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact row_a066_c066

theorem rowsFirst066 : allFin 67 (integerRowAt 66) = true :=
  allFin_complete 67 _ rowsAt066

theorem coverageAt066 (c : CoeffIndex) : pairCoverageAt 66 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact coverage_a066_c066

theorem coverageFirst066 : allFin 67 (pairCoverageAt 66) = true :=
  allFin_complete 67 _ coverageAt066

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
