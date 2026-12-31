/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First052/Pairs052Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite pair_query2164 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/QueryCache/First052/Pairs052Part01.pair_query2164
   digest: Exact pair_query2164 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

def pair2164 : Pair := ⟨(52,58), by decide⟩

theorem pair_query2164 :
    RowPairQueries directData pair2164 2164 77 8 1 [(52,58),(58,52)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[2164]? = some (52,58)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair2165 : Pair := ⟨(52,59), by decide⟩

theorem pair_query2165 :
    RowPairQueries directData pair2165 2165 205 8 1 [(52,59),(59,52)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[2165]? = some (52,59)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair2166 : Pair := ⟨(52,60), by decide⟩

theorem pair_query2166 :
    RowPairQueries directData pair2166 2166 197 8 1 [(52,60),(60,52)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[2166]? = some (52,60)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
