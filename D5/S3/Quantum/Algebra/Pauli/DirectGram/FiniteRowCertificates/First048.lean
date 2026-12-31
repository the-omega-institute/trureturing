/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst048 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First048.rowsFirst048
   digest: Exact rowsFirst048 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First048.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt048 (c : CoeffIndex) : integerRowAt 48 c = true := by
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
  · exact row_a048_c048
  · exact row_a048_c049
  · exact row_a048_c050
  · exact row_a048_c051
  · exact row_a048_c052
  · exact row_a048_c053
  · exact row_a048_c054
  · exact row_a048_c055
  · exact row_a048_c056
  · exact row_a048_c057
  · exact row_a048_c058
  · exact row_a048_c059
  · exact row_a048_c060
  · exact row_a048_c061
  · exact row_a048_c062
  · exact row_a048_c063
  · exact row_a048_c064
  · exact row_a048_c065
  · exact row_a048_c066

theorem rowsFirst048 : allFin 67 (integerRowAt 48) = true :=
  allFin_complete 67 _ rowsAt048

theorem coverageAt048 (c : CoeffIndex) : pairCoverageAt 48 c = true := by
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
  · exact coverage_a048_c048
  · exact coverage_a048_c049
  · exact coverage_a048_c050
  · exact coverage_a048_c051
  · exact coverage_a048_c052
  · exact coverage_a048_c053
  · exact coverage_a048_c054
  · exact coverage_a048_c055
  · exact coverage_a048_c056
  · exact coverage_a048_c057
  · exact coverage_a048_c058
  · exact coverage_a048_c059
  · exact coverage_a048_c060
  · exact coverage_a048_c061
  · exact coverage_a048_c062
  · exact coverage_a048_c063
  · exact coverage_a048_c064
  · exact coverage_a048_c065
  · exact coverage_a048_c066

theorem coverageFirst048 : allFin 67 (pairCoverageAt 48) = true :=
  allFin_complete 67 _ coverageAt048

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
