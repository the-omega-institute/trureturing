/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First035/Pairs035Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite pair_query1773 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First035/Pairs035Part01.pair_query1773
   digest: Exact pair_query1773 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

def pair1773 : Pair := ⟨(35,58), by decide⟩

theorem pair_query1773 :
    RowPairQueries directData pair1773 1773 124 2 1 [(35,58),(58,35)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1773]? = some (35,58)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair1774 : Pair := ⟨(35,59), by decide⟩

theorem pair_query1774 :
    RowPairQueries directData pair1774 1774 252 2 1 [(35,59),(59,35)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1774]? = some (35,59)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair1775 : Pair := ⟨(35,60), by decide⟩

theorem pair_query1775 :
    RowPairQueries directData pair1775 1775 244 2 1 [(35,60),(60,35)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1775]? = some (35,60)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
