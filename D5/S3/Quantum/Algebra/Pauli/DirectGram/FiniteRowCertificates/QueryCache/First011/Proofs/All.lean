/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst011 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First011/Proofs/All.rowsFirst011
   digest: Exact rowsFirst011 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First011.Proofs.Rows03

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt011 (c : CoeffIndex) : integerRowAt 11 c = true := by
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
  · exact row_a011_c011
  · exact row_a011_c012
  · exact row_a011_c013
  · exact row_a011_c014
  · exact row_a011_c015
  · exact row_a011_c016
  · exact row_a011_c017
  · exact row_a011_c018
  · exact row_a011_c019
  · exact row_a011_c020
  · exact row_a011_c021
  · exact row_a011_c022
  · exact row_a011_c023
  · exact row_a011_c024
  · exact row_a011_c025
  · exact row_a011_c026
  · exact row_a011_c027
  · exact row_a011_c028
  · exact row_a011_c029
  · exact row_a011_c030
  · exact row_a011_c031
  · exact row_a011_c032
  · exact row_a011_c033
  · exact row_a011_c034
  · exact row_a011_c035
  · exact row_a011_c036
  · exact row_a011_c037
  · exact row_a011_c038
  · exact row_a011_c039
  · exact row_a011_c040
  · exact row_a011_c041
  · exact row_a011_c042
  · exact row_a011_c043
  · exact row_a011_c044
  · exact row_a011_c045
  · exact row_a011_c046
  · exact row_a011_c047
  · exact row_a011_c048
  · exact row_a011_c049
  · exact row_a011_c050
  · exact row_a011_c051
  · exact row_a011_c052
  · exact row_a011_c053
  · exact row_a011_c054
  · exact row_a011_c055
  · exact row_a011_c056
  · exact row_a011_c057
  · exact row_a011_c058
  · exact row_a011_c059
  · exact row_a011_c060
  · exact row_a011_c061
  · exact row_a011_c062
  · exact row_a011_c063
  · exact row_a011_c064
  · exact row_a011_c065
  · exact row_a011_c066

theorem rowsFirst011 : allFin 67 (integerRowAt 11) = true :=
  allFin_complete 67 _ rowsAt011

theorem coverageAt011 (c : CoeffIndex) : pairCoverageAt 11 c = true := by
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
  · exact coverage_a011_c011
  · exact coverage_a011_c012
  · exact coverage_a011_c013
  · exact coverage_a011_c014
  · exact coverage_a011_c015
  · exact coverage_a011_c016
  · exact coverage_a011_c017
  · exact coverage_a011_c018
  · exact coverage_a011_c019
  · exact coverage_a011_c020
  · exact coverage_a011_c021
  · exact coverage_a011_c022
  · exact coverage_a011_c023
  · exact coverage_a011_c024
  · exact coverage_a011_c025
  · exact coverage_a011_c026
  · exact coverage_a011_c027
  · exact coverage_a011_c028
  · exact coverage_a011_c029
  · exact coverage_a011_c030
  · exact coverage_a011_c031
  · exact coverage_a011_c032
  · exact coverage_a011_c033
  · exact coverage_a011_c034
  · exact coverage_a011_c035
  · exact coverage_a011_c036
  · exact coverage_a011_c037
  · exact coverage_a011_c038
  · exact coverage_a011_c039
  · exact coverage_a011_c040
  · exact coverage_a011_c041
  · exact coverage_a011_c042
  · exact coverage_a011_c043
  · exact coverage_a011_c044
  · exact coverage_a011_c045
  · exact coverage_a011_c046
  · exact coverage_a011_c047
  · exact coverage_a011_c048
  · exact coverage_a011_c049
  · exact coverage_a011_c050
  · exact coverage_a011_c051
  · exact coverage_a011_c052
  · exact coverage_a011_c053
  · exact coverage_a011_c054
  · exact coverage_a011_c055
  · exact coverage_a011_c056
  · exact coverage_a011_c057
  · exact coverage_a011_c058
  · exact coverage_a011_c059
  · exact coverage_a011_c060
  · exact coverage_a011_c061
  · exact coverage_a011_c062
  · exact coverage_a011_c063
  · exact coverage_a011_c064
  · exact coverage_a011_c065
  · exact coverage_a011_c066

theorem coverageFirst011 : allFin 67 (pairCoverageAt 11) = true :=
  allFin_complete 67 _ coverageAt011

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
