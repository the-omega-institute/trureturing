/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst040 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First040.rowsFirst040
   digest: Exact rowsFirst040 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First040.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt040 (c : CoeffIndex) : integerRowAt 40 c = true := by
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
  · exact row_a040_c040
  · exact row_a040_c041
  · exact row_a040_c042
  · exact row_a040_c043
  · exact row_a040_c044
  · exact row_a040_c045
  · exact row_a040_c046
  · exact row_a040_c047
  · exact row_a040_c048
  · exact row_a040_c049
  · exact row_a040_c050
  · exact row_a040_c051
  · exact row_a040_c052
  · exact row_a040_c053
  · exact row_a040_c054
  · exact row_a040_c055
  · exact row_a040_c056
  · exact row_a040_c057
  · exact row_a040_c058
  · exact row_a040_c059
  · exact row_a040_c060
  · exact row_a040_c061
  · exact row_a040_c062
  · exact row_a040_c063
  · exact row_a040_c064
  · exact row_a040_c065
  · exact row_a040_c066

theorem rowsFirst040 : allFin 67 (integerRowAt 40) = true :=
  allFin_complete 67 _ rowsAt040

theorem coverageAt040 (c : CoeffIndex) : pairCoverageAt 40 c = true := by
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
  · exact coverage_a040_c040
  · exact coverage_a040_c041
  · exact coverage_a040_c042
  · exact coverage_a040_c043
  · exact coverage_a040_c044
  · exact coverage_a040_c045
  · exact coverage_a040_c046
  · exact coverage_a040_c047
  · exact coverage_a040_c048
  · exact coverage_a040_c049
  · exact coverage_a040_c050
  · exact coverage_a040_c051
  · exact coverage_a040_c052
  · exact coverage_a040_c053
  · exact coverage_a040_c054
  · exact coverage_a040_c055
  · exact coverage_a040_c056
  · exact coverage_a040_c057
  · exact coverage_a040_c058
  · exact coverage_a040_c059
  · exact coverage_a040_c060
  · exact coverage_a040_c061
  · exact coverage_a040_c062
  · exact coverage_a040_c063
  · exact coverage_a040_c064
  · exact coverage_a040_c065
  · exact coverage_a040_c066

theorem coverageFirst040 : allFin 67 (pairCoverageAt 40) = true :=
  allFin_complete 67 _ coverageAt040

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
