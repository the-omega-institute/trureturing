/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst004 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First004/Proofs/All.rowsFirst004
   digest: Exact rowsFirst004 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Proofs.Rows03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First004.Proofs.Rows04

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt004 (c : CoeffIndex) : integerRowAt 4 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · exact row_a004_c004
  · exact row_a004_c005
  · exact row_a004_c006
  · exact row_a004_c007
  · exact row_a004_c008
  · exact row_a004_c009
  · exact row_a004_c010
  · exact row_a004_c011
  · exact row_a004_c012
  · exact row_a004_c013
  · exact row_a004_c014
  · exact row_a004_c015
  · exact row_a004_c016
  · exact row_a004_c017
  · exact row_a004_c018
  · exact row_a004_c019
  · exact row_a004_c020
  · exact row_a004_c021
  · exact row_a004_c022
  · exact row_a004_c023
  · exact row_a004_c024
  · exact row_a004_c025
  · exact row_a004_c026
  · exact row_a004_c027
  · exact row_a004_c028
  · exact row_a004_c029
  · exact row_a004_c030
  · exact row_a004_c031
  · exact row_a004_c032
  · exact row_a004_c033
  · exact row_a004_c034
  · exact row_a004_c035
  · exact row_a004_c036
  · exact row_a004_c037
  · exact row_a004_c038
  · exact row_a004_c039
  · exact row_a004_c040
  · exact row_a004_c041
  · exact row_a004_c042
  · exact row_a004_c043
  · exact row_a004_c044
  · exact row_a004_c045
  · exact row_a004_c046
  · exact row_a004_c047
  · exact row_a004_c048
  · exact row_a004_c049
  · exact row_a004_c050
  · exact row_a004_c051
  · exact row_a004_c052
  · exact row_a004_c053
  · exact row_a004_c054
  · exact row_a004_c055
  · exact row_a004_c056
  · exact row_a004_c057
  · exact row_a004_c058
  · exact row_a004_c059
  · exact row_a004_c060
  · exact row_a004_c061
  · exact row_a004_c062
  · exact row_a004_c063
  · exact row_a004_c064
  · exact row_a004_c065
  · exact row_a004_c066

theorem rowsFirst004 : allFin 67 (integerRowAt 4) = true :=
  allFin_complete 67 _ rowsAt004

theorem coverageAt004 (c : CoeffIndex) : pairCoverageAt 4 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · exact coverage_a004_c004
  · exact coverage_a004_c005
  · exact coverage_a004_c006
  · exact coverage_a004_c007
  · exact coverage_a004_c008
  · exact coverage_a004_c009
  · exact coverage_a004_c010
  · exact coverage_a004_c011
  · exact coverage_a004_c012
  · exact coverage_a004_c013
  · exact coverage_a004_c014
  · exact coverage_a004_c015
  · exact coverage_a004_c016
  · exact coverage_a004_c017
  · exact coverage_a004_c018
  · exact coverage_a004_c019
  · exact coverage_a004_c020
  · exact coverage_a004_c021
  · exact coverage_a004_c022
  · exact coverage_a004_c023
  · exact coverage_a004_c024
  · exact coverage_a004_c025
  · exact coverage_a004_c026
  · exact coverage_a004_c027
  · exact coverage_a004_c028
  · exact coverage_a004_c029
  · exact coverage_a004_c030
  · exact coverage_a004_c031
  · exact coverage_a004_c032
  · exact coverage_a004_c033
  · exact coverage_a004_c034
  · exact coverage_a004_c035
  · exact coverage_a004_c036
  · exact coverage_a004_c037
  · exact coverage_a004_c038
  · exact coverage_a004_c039
  · exact coverage_a004_c040
  · exact coverage_a004_c041
  · exact coverage_a004_c042
  · exact coverage_a004_c043
  · exact coverage_a004_c044
  · exact coverage_a004_c045
  · exact coverage_a004_c046
  · exact coverage_a004_c047
  · exact coverage_a004_c048
  · exact coverage_a004_c049
  · exact coverage_a004_c050
  · exact coverage_a004_c051
  · exact coverage_a004_c052
  · exact coverage_a004_c053
  · exact coverage_a004_c054
  · exact coverage_a004_c055
  · exact coverage_a004_c056
  · exact coverage_a004_c057
  · exact coverage_a004_c058
  · exact coverage_a004_c059
  · exact coverage_a004_c060
  · exact coverage_a004_c061
  · exact coverage_a004_c062
  · exact coverage_a004_c063
  · exact coverage_a004_c064
  · exact coverage_a004_c065
  · exact coverage_a004_c066

theorem coverageFirst004 : allFin 67 (pairCoverageAt 4) = true :=
  allFin_complete 67 _ coverageAt004

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
