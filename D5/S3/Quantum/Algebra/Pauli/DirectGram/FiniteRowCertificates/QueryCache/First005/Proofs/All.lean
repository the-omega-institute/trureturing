/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst005 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First005/Proofs/All.rowsFirst005
   digest: Exact rowsFirst005 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First005.Proofs.Rows03

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt005 (c : CoeffIndex) : integerRowAt 5 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact row_a005_c005
  · exact row_a005_c006
  · exact row_a005_c007
  · exact row_a005_c008
  · exact row_a005_c009
  · exact row_a005_c010
  · exact row_a005_c011
  · exact row_a005_c012
  · exact row_a005_c013
  · exact row_a005_c014
  · exact row_a005_c015
  · exact row_a005_c016
  · exact row_a005_c017
  · exact row_a005_c018
  · exact row_a005_c019
  · exact row_a005_c020
  · exact row_a005_c021
  · exact row_a005_c022
  · exact row_a005_c023
  · exact row_a005_c024
  · exact row_a005_c025
  · exact row_a005_c026
  · exact row_a005_c027
  · exact row_a005_c028
  · exact row_a005_c029
  · exact row_a005_c030
  · exact row_a005_c031
  · exact row_a005_c032
  · exact row_a005_c033
  · exact row_a005_c034
  · exact row_a005_c035
  · exact row_a005_c036
  · exact row_a005_c037
  · exact row_a005_c038
  · exact row_a005_c039
  · exact row_a005_c040
  · exact row_a005_c041
  · exact row_a005_c042
  · exact row_a005_c043
  · exact row_a005_c044
  · exact row_a005_c045
  · exact row_a005_c046
  · exact row_a005_c047
  · exact row_a005_c048
  · exact row_a005_c049
  · exact row_a005_c050
  · exact row_a005_c051
  · exact row_a005_c052
  · exact row_a005_c053
  · exact row_a005_c054
  · exact row_a005_c055
  · exact row_a005_c056
  · exact row_a005_c057
  · exact row_a005_c058
  · exact row_a005_c059
  · exact row_a005_c060
  · exact row_a005_c061
  · exact row_a005_c062
  · exact row_a005_c063
  · exact row_a005_c064
  · exact row_a005_c065
  · exact row_a005_c066

theorem rowsFirst005 : allFin 67 (integerRowAt 5) = true :=
  allFin_complete 67 _ rowsAt005

theorem coverageAt005 (c : CoeffIndex) : pairCoverageAt 5 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact coverage_a005_c005
  · exact coverage_a005_c006
  · exact coverage_a005_c007
  · exact coverage_a005_c008
  · exact coverage_a005_c009
  · exact coverage_a005_c010
  · exact coverage_a005_c011
  · exact coverage_a005_c012
  · exact coverage_a005_c013
  · exact coverage_a005_c014
  · exact coverage_a005_c015
  · exact coverage_a005_c016
  · exact coverage_a005_c017
  · exact coverage_a005_c018
  · exact coverage_a005_c019
  · exact coverage_a005_c020
  · exact coverage_a005_c021
  · exact coverage_a005_c022
  · exact coverage_a005_c023
  · exact coverage_a005_c024
  · exact coverage_a005_c025
  · exact coverage_a005_c026
  · exact coverage_a005_c027
  · exact coverage_a005_c028
  · exact coverage_a005_c029
  · exact coverage_a005_c030
  · exact coverage_a005_c031
  · exact coverage_a005_c032
  · exact coverage_a005_c033
  · exact coverage_a005_c034
  · exact coverage_a005_c035
  · exact coverage_a005_c036
  · exact coverage_a005_c037
  · exact coverage_a005_c038
  · exact coverage_a005_c039
  · exact coverage_a005_c040
  · exact coverage_a005_c041
  · exact coverage_a005_c042
  · exact coverage_a005_c043
  · exact coverage_a005_c044
  · exact coverage_a005_c045
  · exact coverage_a005_c046
  · exact coverage_a005_c047
  · exact coverage_a005_c048
  · exact coverage_a005_c049
  · exact coverage_a005_c050
  · exact coverage_a005_c051
  · exact coverage_a005_c052
  · exact coverage_a005_c053
  · exact coverage_a005_c054
  · exact coverage_a005_c055
  · exact coverage_a005_c056
  · exact coverage_a005_c057
  · exact coverage_a005_c058
  · exact coverage_a005_c059
  · exact coverage_a005_c060
  · exact coverage_a005_c061
  · exact coverage_a005_c062
  · exact coverage_a005_c063
  · exact coverage_a005_c064
  · exact coverage_a005_c065
  · exact coverage_a005_c066

theorem coverageFirst005 : allFin 67 (pairCoverageAt 5) = true :=
  allFin_complete 67 _ coverageAt005

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
