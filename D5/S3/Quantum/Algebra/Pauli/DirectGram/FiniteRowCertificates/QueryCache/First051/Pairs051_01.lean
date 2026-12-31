import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.CachedQueries

/-! Actual-query branch overlay. Generated source has not been kernel checked. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache

def pair2149 : Pair := ⟨(51,58), by decide⟩

theorem pair_query2149 :
    RowPairQueries directData pair2149 2149 13 8 1 [(51,58),(58,51)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[2149]? = some (51,58)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair2150 : Pair := ⟨(51,59), by decide⟩

theorem pair_query2150 :
    RowPairQueries directData pair2150 2150 141 8 1 [(51,59),(59,51)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[2150]? = some (51,59)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

def pair2151 : Pair := ⟨(51,60), by decide⟩

theorem pair_query2151 :
    RowPairQueries directData pair2151 2151 133 8 1 [(51,60),(60,51)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply row_decode_of_list_query
    change LiteralData.sortedPairs.toList[2151]? = some (51,60)
    decide +kernel
  · decide +kernel
  · decide +kernel
  · apply First066Data.row_location_entry_of_projection_queries
    · decide +kernel
    · decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.QueryCache
