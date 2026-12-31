/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First034/Pairs034Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite pair_query1741 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First034/Pairs034Part01.pair_query1741
   digest: Exact pair_query1741 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

def pair1741 : Pair := ⟨(34,58), by decide⟩

theorem pair_query1741 :
    RowPairQueries directData pair1741 1741 60 2 1 [(34,58),(58,34)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1741]? = some (34,58)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair1742 : Pair := ⟨(34,59), by decide⟩

theorem pair_query1742 :
    RowPairQueries directData pair1742 1742 188 2 1 [(34,59),(59,34)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1742]? = some (34,59)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair1743 : Pair := ⟨(34,60), by decide⟩

theorem pair_query1743 :
    RowPairQueries directData pair1743 1743 180 2 1 [(34,60),(60,34)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[1743]? = some (34,60)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
