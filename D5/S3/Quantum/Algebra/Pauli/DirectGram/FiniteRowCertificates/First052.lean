/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst052 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First052.rowsFirst052
   digest: Exact rowsFirst052 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First052.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt052 (c : CoeffIndex) : integerRowAt 52 c = true := by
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
  · exact row_a052_c052
  · exact row_a052_c053
  · exact row_a052_c054
  · exact row_a052_c055
  · exact row_a052_c056
  · exact row_a052_c057
  · exact row_a052_c058
  · exact row_a052_c059
  · exact row_a052_c060
  · exact row_a052_c061
  · exact row_a052_c062
  · exact row_a052_c063
  · exact row_a052_c064
  · exact row_a052_c065
  · exact row_a052_c066

theorem rowsFirst052 : allFin 67 (integerRowAt 52) = true :=
  allFin_complete 67 _ rowsAt052

theorem coverageAt052 (c : CoeffIndex) : pairCoverageAt 52 c = true := by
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
  · exact coverage_a052_c052
  · exact coverage_a052_c053
  · exact coverage_a052_c054
  · exact coverage_a052_c055
  · exact coverage_a052_c056
  · exact coverage_a052_c057
  · exact coverage_a052_c058
  · exact coverage_a052_c059
  · exact coverage_a052_c060
  · exact coverage_a052_c061
  · exact coverage_a052_c062
  · exact coverage_a052_c063
  · exact coverage_a052_c064
  · exact coverage_a052_c065
  · exact coverage_a052_c066

theorem coverageFirst052 : allFin 67 (pairCoverageAt 52) = true :=
  allFin_complete 67 _ coverageAt052

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
