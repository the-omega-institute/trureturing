/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst050 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First050.rowsFirst050
   digest: Exact rowsFirst050 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First050.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt050 (c : CoeffIndex) : integerRowAt 50 c = true := by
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
  · exact row_a050_c050
  · exact row_a050_c051
  · exact row_a050_c052
  · exact row_a050_c053
  · exact row_a050_c054
  · exact row_a050_c055
  · exact row_a050_c056
  · exact row_a050_c057
  · exact row_a050_c058
  · exact row_a050_c059
  · exact row_a050_c060
  · exact row_a050_c061
  · exact row_a050_c062
  · exact row_a050_c063
  · exact row_a050_c064
  · exact row_a050_c065
  · exact row_a050_c066

theorem rowsFirst050 : allFin 67 (integerRowAt 50) = true :=
  allFin_complete 67 _ rowsAt050

theorem coverageAt050 (c : CoeffIndex) : pairCoverageAt 50 c = true := by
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
  · exact coverage_a050_c050
  · exact coverage_a050_c051
  · exact coverage_a050_c052
  · exact coverage_a050_c053
  · exact coverage_a050_c054
  · exact coverage_a050_c055
  · exact coverage_a050_c056
  · exact coverage_a050_c057
  · exact coverage_a050_c058
  · exact coverage_a050_c059
  · exact coverage_a050_c060
  · exact coverage_a050_c061
  · exact coverage_a050_c062
  · exact coverage_a050_c063
  · exact coverage_a050_c064
  · exact coverage_a050_c065
  · exact coverage_a050_c066

theorem coverageFirst050 : allFin 67 (pairCoverageAt 50) = true :=
  allFin_complete 67 _ coverageAt050

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
