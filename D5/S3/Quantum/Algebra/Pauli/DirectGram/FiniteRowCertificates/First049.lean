/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst049 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First049.rowsFirst049
   digest: Exact rowsFirst049 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First049.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt049 (c : CoeffIndex) : integerRowAt 49 c = true := by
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
  · exact row_a049_c049
  · exact row_a049_c050
  · exact row_a049_c051
  · exact row_a049_c052
  · exact row_a049_c053
  · exact row_a049_c054
  · exact row_a049_c055
  · exact row_a049_c056
  · exact row_a049_c057
  · exact row_a049_c058
  · exact row_a049_c059
  · exact row_a049_c060
  · exact row_a049_c061
  · exact row_a049_c062
  · exact row_a049_c063
  · exact row_a049_c064
  · exact row_a049_c065
  · exact row_a049_c066

theorem rowsFirst049 : allFin 67 (integerRowAt 49) = true :=
  allFin_complete 67 _ rowsAt049

theorem coverageAt049 (c : CoeffIndex) : pairCoverageAt 49 c = true := by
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
  · exact coverage_a049_c049
  · exact coverage_a049_c050
  · exact coverage_a049_c051
  · exact coverage_a049_c052
  · exact coverage_a049_c053
  · exact coverage_a049_c054
  · exact coverage_a049_c055
  · exact coverage_a049_c056
  · exact coverage_a049_c057
  · exact coverage_a049_c058
  · exact coverage_a049_c059
  · exact coverage_a049_c060
  · exact coverage_a049_c061
  · exact coverage_a049_c062
  · exact coverage_a049_c063
  · exact coverage_a049_c064
  · exact coverage_a049_c065
  · exact coverage_a049_c066

theorem coverageFirst049 : allFin 67 (pairCoverageAt 49) = true :=
  allFin_complete 67 _ coverageAt049

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
