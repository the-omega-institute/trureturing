/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First000/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst000 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First000/Proofs/All.rowsFirst000
   digest: Exact rowsFirst000 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First000.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First000.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First000.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First000.Proofs.Rows03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First000.Proofs.Rows04

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt000 (c : CoeffIndex) : integerRowAt 0 c = true := by
  fin_cases c
  · exact row_a000_c000
  · exact row_a000_c001
  · exact row_a000_c002
  · exact row_a000_c003
  · exact row_a000_c004
  · exact row_a000_c005
  · exact row_a000_c006
  · exact row_a000_c007
  · exact row_a000_c008
  · exact row_a000_c009
  · exact row_a000_c010
  · exact row_a000_c011
  · exact row_a000_c012
  · exact row_a000_c013
  · exact row_a000_c014
  · exact row_a000_c015
  · exact row_a000_c016
  · exact row_a000_c017
  · exact row_a000_c018
  · exact row_a000_c019
  · exact row_a000_c020
  · exact row_a000_c021
  · exact row_a000_c022
  · exact row_a000_c023
  · exact row_a000_c024
  · exact row_a000_c025
  · exact row_a000_c026
  · exact row_a000_c027
  · exact row_a000_c028
  · exact row_a000_c029
  · exact row_a000_c030
  · exact row_a000_c031
  · exact row_a000_c032
  · exact row_a000_c033
  · exact row_a000_c034
  · exact row_a000_c035
  · exact row_a000_c036
  · exact row_a000_c037
  · exact row_a000_c038
  · exact row_a000_c039
  · exact row_a000_c040
  · exact row_a000_c041
  · exact row_a000_c042
  · exact row_a000_c043
  · exact row_a000_c044
  · exact row_a000_c045
  · exact row_a000_c046
  · exact row_a000_c047
  · exact row_a000_c048
  · exact row_a000_c049
  · exact row_a000_c050
  · exact row_a000_c051
  · exact row_a000_c052
  · exact row_a000_c053
  · exact row_a000_c054
  · exact row_a000_c055
  · exact row_a000_c056
  · exact row_a000_c057
  · exact row_a000_c058
  · exact row_a000_c059
  · exact row_a000_c060
  · exact row_a000_c061
  · exact row_a000_c062
  · exact row_a000_c063
  · exact row_a000_c064
  · exact row_a000_c065
  · exact row_a000_c066

theorem rowsFirst000 : allFin 67 (integerRowAt 0) = true :=
  allFin_complete 67 _ rowsAt000

theorem coverageAt000 (c : CoeffIndex) : pairCoverageAt 0 c = true := by
  fin_cases c
  · exact coverage_a000_c000
  · exact coverage_a000_c001
  · exact coverage_a000_c002
  · exact coverage_a000_c003
  · exact coverage_a000_c004
  · exact coverage_a000_c005
  · exact coverage_a000_c006
  · exact coverage_a000_c007
  · exact coverage_a000_c008
  · exact coverage_a000_c009
  · exact coverage_a000_c010
  · exact coverage_a000_c011
  · exact coverage_a000_c012
  · exact coverage_a000_c013
  · exact coverage_a000_c014
  · exact coverage_a000_c015
  · exact coverage_a000_c016
  · exact coverage_a000_c017
  · exact coverage_a000_c018
  · exact coverage_a000_c019
  · exact coverage_a000_c020
  · exact coverage_a000_c021
  · exact coverage_a000_c022
  · exact coverage_a000_c023
  · exact coverage_a000_c024
  · exact coverage_a000_c025
  · exact coverage_a000_c026
  · exact coverage_a000_c027
  · exact coverage_a000_c028
  · exact coverage_a000_c029
  · exact coverage_a000_c030
  · exact coverage_a000_c031
  · exact coverage_a000_c032
  · exact coverage_a000_c033
  · exact coverage_a000_c034
  · exact coverage_a000_c035
  · exact coverage_a000_c036
  · exact coverage_a000_c037
  · exact coverage_a000_c038
  · exact coverage_a000_c039
  · exact coverage_a000_c040
  · exact coverage_a000_c041
  · exact coverage_a000_c042
  · exact coverage_a000_c043
  · exact coverage_a000_c044
  · exact coverage_a000_c045
  · exact coverage_a000_c046
  · exact coverage_a000_c047
  · exact coverage_a000_c048
  · exact coverage_a000_c049
  · exact coverage_a000_c050
  · exact coverage_a000_c051
  · exact coverage_a000_c052
  · exact coverage_a000_c053
  · exact coverage_a000_c054
  · exact coverage_a000_c055
  · exact coverage_a000_c056
  · exact coverage_a000_c057
  · exact coverage_a000_c058
  · exact coverage_a000_c059
  · exact coverage_a000_c060
  · exact coverage_a000_c061
  · exact coverage_a000_c062
  · exact coverage_a000_c063
  · exact coverage_a000_c064
  · exact coverage_a000_c065
  · exact coverage_a000_c066

theorem coverageFirst000 : allFin 67 (pairCoverageAt 0) = true :=
  allFin_complete 67 _ coverageAt000

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
