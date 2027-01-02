/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst013 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First013/Proofs/All.rowsFirst013
   digest: Exact rowsFirst013 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First013.Proofs.Rows03

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt013 (c : CoeffIndex) : integerRowAt 13 c = true := by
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
  · exact row_a013_c013
  · exact row_a013_c014
  · exact row_a013_c015
  · exact row_a013_c016
  · exact row_a013_c017
  · exact row_a013_c018
  · exact row_a013_c019
  · exact row_a013_c020
  · exact row_a013_c021
  · exact row_a013_c022
  · exact row_a013_c023
  · exact row_a013_c024
  · exact row_a013_c025
  · exact row_a013_c026
  · exact row_a013_c027
  · exact row_a013_c028
  · exact row_a013_c029
  · exact row_a013_c030
  · exact row_a013_c031
  · exact row_a013_c032
  · exact row_a013_c033
  · exact row_a013_c034
  · exact row_a013_c035
  · exact row_a013_c036
  · exact row_a013_c037
  · exact row_a013_c038
  · exact row_a013_c039
  · exact row_a013_c040
  · exact row_a013_c041
  · exact row_a013_c042
  · exact row_a013_c043
  · exact row_a013_c044
  · exact row_a013_c045
  · exact row_a013_c046
  · exact row_a013_c047
  · exact row_a013_c048
  · exact row_a013_c049
  · exact row_a013_c050
  · exact row_a013_c051
  · exact row_a013_c052
  · exact row_a013_c053
  · exact row_a013_c054
  · exact row_a013_c055
  · exact row_a013_c056
  · exact row_a013_c057
  · exact row_a013_c058
  · exact row_a013_c059
  · exact row_a013_c060
  · exact row_a013_c061
  · exact row_a013_c062
  · exact row_a013_c063
  · exact row_a013_c064
  · exact row_a013_c065
  · exact row_a013_c066

theorem rowsFirst013 : allFin 67 (integerRowAt 13) = true :=
  allFin_complete 67 _ rowsAt013

theorem coverageAt013 (c : CoeffIndex) : pairCoverageAt 13 c = true := by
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
  · exact coverage_a013_c013
  · exact coverage_a013_c014
  · exact coverage_a013_c015
  · exact coverage_a013_c016
  · exact coverage_a013_c017
  · exact coverage_a013_c018
  · exact coverage_a013_c019
  · exact coverage_a013_c020
  · exact coverage_a013_c021
  · exact coverage_a013_c022
  · exact coverage_a013_c023
  · exact coverage_a013_c024
  · exact coverage_a013_c025
  · exact coverage_a013_c026
  · exact coverage_a013_c027
  · exact coverage_a013_c028
  · exact coverage_a013_c029
  · exact coverage_a013_c030
  · exact coverage_a013_c031
  · exact coverage_a013_c032
  · exact coverage_a013_c033
  · exact coverage_a013_c034
  · exact coverage_a013_c035
  · exact coverage_a013_c036
  · exact coverage_a013_c037
  · exact coverage_a013_c038
  · exact coverage_a013_c039
  · exact coverage_a013_c040
  · exact coverage_a013_c041
  · exact coverage_a013_c042
  · exact coverage_a013_c043
  · exact coverage_a013_c044
  · exact coverage_a013_c045
  · exact coverage_a013_c046
  · exact coverage_a013_c047
  · exact coverage_a013_c048
  · exact coverage_a013_c049
  · exact coverage_a013_c050
  · exact coverage_a013_c051
  · exact coverage_a013_c052
  · exact coverage_a013_c053
  · exact coverage_a013_c054
  · exact coverage_a013_c055
  · exact coverage_a013_c056
  · exact coverage_a013_c057
  · exact coverage_a013_c058
  · exact coverage_a013_c059
  · exact coverage_a013_c060
  · exact coverage_a013_c061
  · exact coverage_a013_c062
  · exact coverage_a013_c063
  · exact coverage_a013_c064
  · exact coverage_a013_c065
  · exact coverage_a013_c066

theorem coverageFirst013 : allFin 67 (pairCoverageAt 13) = true :=
  allFin_complete 67 _ coverageAt013

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
