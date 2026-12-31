/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst042 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First042.rowsFirst042
   digest: Exact rowsFirst042 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First042.Rows01

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt042 (c : CoeffIndex) : integerRowAt 42 c = true := by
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
  · exact row_a042_c042
  · exact row_a042_c043
  · exact row_a042_c044
  · exact row_a042_c045
  · exact row_a042_c046
  · exact row_a042_c047
  · exact row_a042_c048
  · exact row_a042_c049
  · exact row_a042_c050
  · exact row_a042_c051
  · exact row_a042_c052
  · exact row_a042_c053
  · exact row_a042_c054
  · exact row_a042_c055
  · exact row_a042_c056
  · exact row_a042_c057
  · exact row_a042_c058
  · exact row_a042_c059
  · exact row_a042_c060
  · exact row_a042_c061
  · exact row_a042_c062
  · exact row_a042_c063
  · exact row_a042_c064
  · exact row_a042_c065
  · exact row_a042_c066

theorem rowsFirst042 : allFin 67 (integerRowAt 42) = true :=
  allFin_complete 67 _ rowsAt042

theorem coverageAt042 (c : CoeffIndex) : pairCoverageAt 42 c = true := by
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
  · exact coverage_a042_c042
  · exact coverage_a042_c043
  · exact coverage_a042_c044
  · exact coverage_a042_c045
  · exact coverage_a042_c046
  · exact coverage_a042_c047
  · exact coverage_a042_c048
  · exact coverage_a042_c049
  · exact coverage_a042_c050
  · exact coverage_a042_c051
  · exact coverage_a042_c052
  · exact coverage_a042_c053
  · exact coverage_a042_c054
  · exact coverage_a042_c055
  · exact coverage_a042_c056
  · exact coverage_a042_c057
  · exact coverage_a042_c058
  · exact coverage_a042_c059
  · exact coverage_a042_c060
  · exact coverage_a042_c061
  · exact coverage_a042_c062
  · exact coverage_a042_c063
  · exact coverage_a042_c064
  · exact coverage_a042_c065
  · exact coverage_a042_c066

theorem coverageFirst042 : allFin 67 (pairCoverageAt 42) = true :=
  allFin_complete 67 _ coverageAt042

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
