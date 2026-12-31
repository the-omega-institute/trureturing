/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst016 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First016/All.rowsFirst016
   digest: Exact rowsFirst016 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First016.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First016.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First016.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First016.Rows03

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt016 (c : CoeffIndex) : integerRowAt 16 c = true := by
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
  · exact row_a016_c016
  · exact row_a016_c017
  · exact row_a016_c018
  · exact row_a016_c019
  · exact row_a016_c020
  · exact row_a016_c021
  · exact row_a016_c022
  · exact row_a016_c023
  · exact row_a016_c024
  · exact row_a016_c025
  · exact row_a016_c026
  · exact row_a016_c027
  · exact row_a016_c028
  · exact row_a016_c029
  · exact row_a016_c030
  · exact row_a016_c031
  · exact row_a016_c032
  · exact row_a016_c033
  · exact row_a016_c034
  · exact row_a016_c035
  · exact row_a016_c036
  · exact row_a016_c037
  · exact row_a016_c038
  · exact row_a016_c039
  · exact row_a016_c040
  · exact row_a016_c041
  · exact row_a016_c042
  · exact row_a016_c043
  · exact row_a016_c044
  · exact row_a016_c045
  · exact row_a016_c046
  · exact row_a016_c047
  · exact row_a016_c048
  · exact row_a016_c049
  · exact row_a016_c050
  · exact row_a016_c051
  · exact row_a016_c052
  · exact row_a016_c053
  · exact row_a016_c054
  · exact row_a016_c055
  · exact row_a016_c056
  · exact row_a016_c057
  · exact row_a016_c058
  · exact row_a016_c059
  · exact row_a016_c060
  · exact row_a016_c061
  · exact row_a016_c062
  · exact row_a016_c063
  · exact row_a016_c064
  · exact row_a016_c065
  · exact row_a016_c066

theorem rowsFirst016 : allFin 67 (integerRowAt 16) = true :=
  allFin_complete 67 _ rowsAt016

theorem coverageAt016 (c : CoeffIndex) : pairCoverageAt 16 c = true := by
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
  · exact coverage_a016_c016
  · exact coverage_a016_c017
  · exact coverage_a016_c018
  · exact coverage_a016_c019
  · exact coverage_a016_c020
  · exact coverage_a016_c021
  · exact coverage_a016_c022
  · exact coverage_a016_c023
  · exact coverage_a016_c024
  · exact coverage_a016_c025
  · exact coverage_a016_c026
  · exact coverage_a016_c027
  · exact coverage_a016_c028
  · exact coverage_a016_c029
  · exact coverage_a016_c030
  · exact coverage_a016_c031
  · exact coverage_a016_c032
  · exact coverage_a016_c033
  · exact coverage_a016_c034
  · exact coverage_a016_c035
  · exact coverage_a016_c036
  · exact coverage_a016_c037
  · exact coverage_a016_c038
  · exact coverage_a016_c039
  · exact coverage_a016_c040
  · exact coverage_a016_c041
  · exact coverage_a016_c042
  · exact coverage_a016_c043
  · exact coverage_a016_c044
  · exact coverage_a016_c045
  · exact coverage_a016_c046
  · exact coverage_a016_c047
  · exact coverage_a016_c048
  · exact coverage_a016_c049
  · exact coverage_a016_c050
  · exact coverage_a016_c051
  · exact coverage_a016_c052
  · exact coverage_a016_c053
  · exact coverage_a016_c054
  · exact coverage_a016_c055
  · exact coverage_a016_c056
  · exact coverage_a016_c057
  · exact coverage_a016_c058
  · exact coverage_a016_c059
  · exact coverage_a016_c060
  · exact coverage_a016_c061
  · exact coverage_a016_c062
  · exact coverage_a016_c063
  · exact coverage_a016_c064
  · exact coverage_a016_c065
  · exact coverage_a016_c066

theorem coverageFirst016 : allFin 67 (pairCoverageAt 16) = true :=
  allFin_complete 67 _ coverageAt016

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
