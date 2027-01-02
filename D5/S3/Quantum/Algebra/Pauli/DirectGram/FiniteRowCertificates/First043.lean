/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst043 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First043.rowsFirst043
   digest: Exact rowsFirst043 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First043.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt043 (c : CoeffIndex) : integerRowAt 43 c = true := by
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
  · exact row_a043_c043
  · exact row_a043_c044
  · exact row_a043_c045
  · exact row_a043_c046
  · exact row_a043_c047
  · exact row_a043_c048
  · exact row_a043_c049
  · exact row_a043_c050
  · exact row_a043_c051
  · exact row_a043_c052
  · exact row_a043_c053
  · exact row_a043_c054
  · exact row_a043_c055
  · exact row_a043_c056
  · exact row_a043_c057
  · exact row_a043_c058
  · exact row_a043_c059
  · exact row_a043_c060
  · exact row_a043_c061
  · exact row_a043_c062
  · exact row_a043_c063
  · exact row_a043_c064
  · exact row_a043_c065
  · exact row_a043_c066

theorem rowsFirst043 : allFin 67 (integerRowAt 43) = true :=
  allFin_complete 67 _ rowsAt043

theorem coverageAt043 (c : CoeffIndex) : pairCoverageAt 43 c = true := by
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
  · exact coverage_a043_c043
  · exact coverage_a043_c044
  · exact coverage_a043_c045
  · exact coverage_a043_c046
  · exact coverage_a043_c047
  · exact coverage_a043_c048
  · exact coverage_a043_c049
  · exact coverage_a043_c050
  · exact coverage_a043_c051
  · exact coverage_a043_c052
  · exact coverage_a043_c053
  · exact coverage_a043_c054
  · exact coverage_a043_c055
  · exact coverage_a043_c056
  · exact coverage_a043_c057
  · exact coverage_a043_c058
  · exact coverage_a043_c059
  · exact coverage_a043_c060
  · exact coverage_a043_c061
  · exact coverage_a043_c062
  · exact coverage_a043_c063
  · exact coverage_a043_c064
  · exact coverage_a043_c065
  · exact coverage_a043_c066

theorem coverageFirst043 : allFin 67 (pairCoverageAt 43) = true :=
  allFin_complete 67 _ coverageAt043

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
