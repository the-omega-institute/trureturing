/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite rowsFirst008 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First008/Proofs/All.rowsFirst008
   digest: Exact rowsFirst008 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Proofs.Rows00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Proofs.Rows01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Proofs.Rows02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First008.Proofs.Rows03

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem rowsAt008 (c : CoeffIndex) : integerRowAt 8 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact row_a008_c008
  · exact row_a008_c009
  · exact row_a008_c010
  · exact row_a008_c011
  · exact row_a008_c012
  · exact row_a008_c013
  · exact row_a008_c014
  · exact row_a008_c015
  · exact row_a008_c016
  · exact row_a008_c017
  · exact row_a008_c018
  · exact row_a008_c019
  · exact row_a008_c020
  · exact row_a008_c021
  · exact row_a008_c022
  · exact row_a008_c023
  · exact row_a008_c024
  · exact row_a008_c025
  · exact row_a008_c026
  · exact row_a008_c027
  · exact row_a008_c028
  · exact row_a008_c029
  · exact row_a008_c030
  · exact row_a008_c031
  · exact row_a008_c032
  · exact row_a008_c033
  · exact row_a008_c034
  · exact row_a008_c035
  · exact row_a008_c036
  · exact row_a008_c037
  · exact row_a008_c038
  · exact row_a008_c039
  · exact row_a008_c040
  · exact row_a008_c041
  · exact row_a008_c042
  · exact row_a008_c043
  · exact row_a008_c044
  · exact row_a008_c045
  · exact row_a008_c046
  · exact row_a008_c047
  · exact row_a008_c048
  · exact row_a008_c049
  · exact row_a008_c050
  · exact row_a008_c051
  · exact row_a008_c052
  · exact row_a008_c053
  · exact row_a008_c054
  · exact row_a008_c055
  · exact row_a008_c056
  · exact row_a008_c057
  · exact row_a008_c058
  · exact row_a008_c059
  · exact row_a008_c060
  · exact row_a008_c061
  · exact row_a008_c062
  · exact row_a008_c063
  · exact row_a008_c064
  · exact row_a008_c065
  · exact row_a008_c066

theorem rowsFirst008 : allFin 67 (integerRowAt 8) = true :=
  allFin_complete 67 _ rowsAt008

theorem coverageAt008 (c : CoeffIndex) : pairCoverageAt 8 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact coverage_a008_c008
  · exact coverage_a008_c009
  · exact coverage_a008_c010
  · exact coverage_a008_c011
  · exact coverage_a008_c012
  · exact coverage_a008_c013
  · exact coverage_a008_c014
  · exact coverage_a008_c015
  · exact coverage_a008_c016
  · exact coverage_a008_c017
  · exact coverage_a008_c018
  · exact coverage_a008_c019
  · exact coverage_a008_c020
  · exact coverage_a008_c021
  · exact coverage_a008_c022
  · exact coverage_a008_c023
  · exact coverage_a008_c024
  · exact coverage_a008_c025
  · exact coverage_a008_c026
  · exact coverage_a008_c027
  · exact coverage_a008_c028
  · exact coverage_a008_c029
  · exact coverage_a008_c030
  · exact coverage_a008_c031
  · exact coverage_a008_c032
  · exact coverage_a008_c033
  · exact coverage_a008_c034
  · exact coverage_a008_c035
  · exact coverage_a008_c036
  · exact coverage_a008_c037
  · exact coverage_a008_c038
  · exact coverage_a008_c039
  · exact coverage_a008_c040
  · exact coverage_a008_c041
  · exact coverage_a008_c042
  · exact coverage_a008_c043
  · exact coverage_a008_c044
  · exact coverage_a008_c045
  · exact coverage_a008_c046
  · exact coverage_a008_c047
  · exact coverage_a008_c048
  · exact coverage_a008_c049
  · exact coverage_a008_c050
  · exact coverage_a008_c051
  · exact coverage_a008_c052
  · exact coverage_a008_c053
  · exact coverage_a008_c054
  · exact coverage_a008_c055
  · exact coverage_a008_c056
  · exact coverage_a008_c057
  · exact coverage_a008_c058
  · exact coverage_a008_c059
  · exact coverage_a008_c060
  · exact coverage_a008_c061
  · exact coverage_a008_c062
  · exact coverage_a008_c063
  · exact coverage_a008_c064
  · exact coverage_a008_c065
  · exact coverage_a008_c066

theorem coverageFirst008 : allFin 67 (pairCoverageAt 8) = true :=
  allFin_complete 67 _ coverageAt008

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
