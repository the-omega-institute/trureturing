/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First036/Pairs036Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite pair_query1804 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First036/Pairs036Part01.pair_query1804
   digest: Exact pair_query1804 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

def pair1804 : Pair := ⟨(36,58), by decide⟩

theorem pair_query1804 :
    RowPairQueries directData pair1804 1804 120 2 1 [(36,58),(58,36)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1804]? = some (36,58)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair1805 : Pair := ⟨(36,59), by decide⟩

theorem pair_query1805 :
    RowPairQueries directData pair1805 1805 248 2 1 [(36,59),(59,36)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1805]? = some (36,59)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair1806 : Pair := ⟨(36,60), by decide⟩

theorem pair_query1806 :
    RowPairQueries directData pair1806 1806 240 2 1 [(36,60),(60,36)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1806]? = some (36,60)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
