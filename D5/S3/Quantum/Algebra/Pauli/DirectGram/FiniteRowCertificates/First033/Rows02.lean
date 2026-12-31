/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/Rows02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite row_a033_c066 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/First033/Rows02.row_a033_c066
   digest: Exact row_a033_c066 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First033.Columns29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First034.MapsAndSupport034
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First035.MapsAndSupport035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First036.MapsAndSupport036
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First040.MapsAndSupport040
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First044.MapsAndSupport044
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First045.MapsAndSupport045
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First046.MapsAndSupport046
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First050.MapsAndSupport050
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First054.MapsAndSupport054
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First055.MapsAndSupport055
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First056.MapsAndSupport056
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.First060.MapsAndSupport060
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.QueryCache.MapsAndSupport065

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

open QueryCache

theorem checked_row1716 :
    checkIntSupportedRow integerGrams directData pair1716 = true := by
  unfold checkIntSupportedRow
  rw [pair_query1716.xor, columns_query144, row_columns_fold]
  apply allFin_complete
  intro k
  fin_cases k
  · exact coefficient_1716_0060
  · exact coefficient_1716_0125
  · exact coefficient_1716_0189
  · exact coefficient_1716_0252
  · exact coefficient_1716_0502
  · exact coefficient_1716_0733
  · exact coefficient_1716_0948
  · exact coefficient_1716_1147
  · exact coefficient_1716_1456
  · exact coefficient_1716_1716
  · exact coefficient_1716_1826
  · exact coefficient_1716_1854
  · exact coefficient_1716_1881
  · exact coefficient_1716_1907

theorem coverage_row1716 :
    checkPairCoverage directData pair1716 = true := by
  apply row_coverage_of_columns directData pair1716 columns144
    (by rw [pair_query1716.xor, columns_query144])
    ⟨9, by decide⟩
  exact pair_query1716.decode

theorem row_a033_c066 : integerRowAt 33 66 = true := by
  exact integerRowAt_of_checked 33 66 (by decide) checked_row1716

theorem coverage_a033_c066 : pairCoverageAt 33 66 = true := by
  exact pairCoverageAt_of_checked 33 66 (by decide) coverage_row1716

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
