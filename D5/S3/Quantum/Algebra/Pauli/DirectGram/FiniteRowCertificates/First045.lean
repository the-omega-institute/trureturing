/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst045 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First045.rowsFirst045
   digest: Exact rowsFirst045 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First045.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt045 (c : CoeffIndex) : integerRowAt 45 c = true := by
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
  · exact row_a045_c045
  · exact row_a045_c046
  · exact row_a045_c047
  · exact row_a045_c048
  · exact row_a045_c049
  · exact row_a045_c050
  · exact row_a045_c051
  · exact row_a045_c052
  · exact row_a045_c053
  · exact row_a045_c054
  · exact row_a045_c055
  · exact row_a045_c056
  · exact row_a045_c057
  · exact row_a045_c058
  · exact row_a045_c059
  · exact row_a045_c060
  · exact row_a045_c061
  · exact row_a045_c062
  · exact row_a045_c063
  · exact row_a045_c064
  · exact row_a045_c065
  · exact row_a045_c066

theorem rowsFirst045 : allFin 67 (integerRowAt 45) = true :=
  allFin_complete 67 _ rowsAt045

theorem coverageAt045 (c : CoeffIndex) : pairCoverageAt 45 c = true := by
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
  · exact coverage_a045_c045
  · exact coverage_a045_c046
  · exact coverage_a045_c047
  · exact coverage_a045_c048
  · exact coverage_a045_c049
  · exact coverage_a045_c050
  · exact coverage_a045_c051
  · exact coverage_a045_c052
  · exact coverage_a045_c053
  · exact coverage_a045_c054
  · exact coverage_a045_c055
  · exact coverage_a045_c056
  · exact coverage_a045_c057
  · exact coverage_a045_c058
  · exact coverage_a045_c059
  · exact coverage_a045_c060
  · exact coverage_a045_c061
  · exact coverage_a045_c062
  · exact coverage_a045_c063
  · exact coverage_a045_c064
  · exact coverage_a045_c065
  · exact coverage_a045_c066

theorem coverageFirst045 : allFin 67 (pairCoverageAt 45) = true :=
  allFin_complete 67 _ coverageAt045

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
