/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst001 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First001/Proofs/All.rowsFirst001
   digest: Exact rowsFirst001 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Proofs.Rows03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First001.Proofs.Rows04

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt001 (c : CoeffIndex) : integerRowAt 1 c = true := by
  fin_cases c
  · rfl
  · exact row_a001_c001
  · exact row_a001_c002
  · exact row_a001_c003
  · exact row_a001_c004
  · exact row_a001_c005
  · exact row_a001_c006
  · exact row_a001_c007
  · exact row_a001_c008
  · exact row_a001_c009
  · exact row_a001_c010
  · exact row_a001_c011
  · exact row_a001_c012
  · exact row_a001_c013
  · exact row_a001_c014
  · exact row_a001_c015
  · exact row_a001_c016
  · exact row_a001_c017
  · exact row_a001_c018
  · exact row_a001_c019
  · exact row_a001_c020
  · exact row_a001_c021
  · exact row_a001_c022
  · exact row_a001_c023
  · exact row_a001_c024
  · exact row_a001_c025
  · exact row_a001_c026
  · exact row_a001_c027
  · exact row_a001_c028
  · exact row_a001_c029
  · exact row_a001_c030
  · exact row_a001_c031
  · exact row_a001_c032
  · exact row_a001_c033
  · exact row_a001_c034
  · exact row_a001_c035
  · exact row_a001_c036
  · exact row_a001_c037
  · exact row_a001_c038
  · exact row_a001_c039
  · exact row_a001_c040
  · exact row_a001_c041
  · exact row_a001_c042
  · exact row_a001_c043
  · exact row_a001_c044
  · exact row_a001_c045
  · exact row_a001_c046
  · exact row_a001_c047
  · exact row_a001_c048
  · exact row_a001_c049
  · exact row_a001_c050
  · exact row_a001_c051
  · exact row_a001_c052
  · exact row_a001_c053
  · exact row_a001_c054
  · exact row_a001_c055
  · exact row_a001_c056
  · exact row_a001_c057
  · exact row_a001_c058
  · exact row_a001_c059
  · exact row_a001_c060
  · exact row_a001_c061
  · exact row_a001_c062
  · exact row_a001_c063
  · exact row_a001_c064
  · exact row_a001_c065
  · exact row_a001_c066

theorem rowsFirst001 : allFin 67 (integerRowAt 1) = true :=
  allFin_complete 67 _ rowsAt001

theorem coverageAt001 (c : CoeffIndex) : pairCoverageAt 1 c = true := by
  fin_cases c
  · rfl
  · exact coverage_a001_c001
  · exact coverage_a001_c002
  · exact coverage_a001_c003
  · exact coverage_a001_c004
  · exact coverage_a001_c005
  · exact coverage_a001_c006
  · exact coverage_a001_c007
  · exact coverage_a001_c008
  · exact coverage_a001_c009
  · exact coverage_a001_c010
  · exact coverage_a001_c011
  · exact coverage_a001_c012
  · exact coverage_a001_c013
  · exact coverage_a001_c014
  · exact coverage_a001_c015
  · exact coverage_a001_c016
  · exact coverage_a001_c017
  · exact coverage_a001_c018
  · exact coverage_a001_c019
  · exact coverage_a001_c020
  · exact coverage_a001_c021
  · exact coverage_a001_c022
  · exact coverage_a001_c023
  · exact coverage_a001_c024
  · exact coverage_a001_c025
  · exact coverage_a001_c026
  · exact coverage_a001_c027
  · exact coverage_a001_c028
  · exact coverage_a001_c029
  · exact coverage_a001_c030
  · exact coverage_a001_c031
  · exact coverage_a001_c032
  · exact coverage_a001_c033
  · exact coverage_a001_c034
  · exact coverage_a001_c035
  · exact coverage_a001_c036
  · exact coverage_a001_c037
  · exact coverage_a001_c038
  · exact coverage_a001_c039
  · exact coverage_a001_c040
  · exact coverage_a001_c041
  · exact coverage_a001_c042
  · exact coverage_a001_c043
  · exact coverage_a001_c044
  · exact coverage_a001_c045
  · exact coverage_a001_c046
  · exact coverage_a001_c047
  · exact coverage_a001_c048
  · exact coverage_a001_c049
  · exact coverage_a001_c050
  · exact coverage_a001_c051
  · exact coverage_a001_c052
  · exact coverage_a001_c053
  · exact coverage_a001_c054
  · exact coverage_a001_c055
  · exact coverage_a001_c056
  · exact coverage_a001_c057
  · exact coverage_a001_c058
  · exact coverage_a001_c059
  · exact coverage_a001_c060
  · exact coverage_a001_c061
  · exact coverage_a001_c062
  · exact coverage_a001_c063
  · exact coverage_a001_c064
  · exact coverage_a001_c065
  · exact coverage_a001_c066

theorem coverageFirst001 : allFin 67 (pairCoverageAt 1) = true :=
  allFin_complete 67 _ coverageAt001

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
