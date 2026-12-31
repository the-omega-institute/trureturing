/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst051 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First051.rowsFirst051
   digest: Exact rowsFirst051 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First051.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt051 (c : CoeffIndex) : integerRowAt 51 c = true := by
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
  · exact row_a051_c051
  · exact row_a051_c052
  · exact row_a051_c053
  · exact row_a051_c054
  · exact row_a051_c055
  · exact row_a051_c056
  · exact row_a051_c057
  · exact row_a051_c058
  · exact row_a051_c059
  · exact row_a051_c060
  · exact row_a051_c061
  · exact row_a051_c062
  · exact row_a051_c063
  · exact row_a051_c064
  · exact row_a051_c065
  · exact row_a051_c066

theorem rowsFirst051 : allFin 67 (integerRowAt 51) = true :=
  allFin_complete 67 _ rowsAt051

theorem coverageAt051 (c : CoeffIndex) : pairCoverageAt 51 c = true := by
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
  · exact coverage_a051_c051
  · exact coverage_a051_c052
  · exact coverage_a051_c053
  · exact coverage_a051_c054
  · exact coverage_a051_c055
  · exact coverage_a051_c056
  · exact coverage_a051_c057
  · exact coverage_a051_c058
  · exact coverage_a051_c059
  · exact coverage_a051_c060
  · exact coverage_a051_c061
  · exact coverage_a051_c062
  · exact coverage_a051_c063
  · exact coverage_a051_c064
  · exact coverage_a051_c065
  · exact coverage_a051_c066

theorem coverageFirst051 : allFin 67 (pairCoverageAt 51) = true :=
  allFin_complete 67 _ coverageAt051

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
