/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart11
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart11.holo_row_code203_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code203_index000 :
    HoloNaturalRow directData (203 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 203 0 877 (sortPair 14 44) 1
  · change directData.holoMaps[203]!.pairNumbers[0]! = 877
    rw [holo_numbers_code203]
    decide
  · exact row_decode_of_list_query directData 877 (sortPair 14 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 44) 8 12 3 0 203
      masks014 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[203]!.signs[0]! = 1
    rw [holo_signs_code203]
    decide
  · exact Or.inl rfl

theorem holo_row_code203_index001 :
    HoloNaturalRow directData (203 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 203 1 1078 (sortPair 18 43) 1
  · change directData.holoMaps[203]!.pairNumbers[1]! = 1078
    rw [holo_numbers_code203]
    decide
  · exact row_decode_of_list_query directData 1078 (sortPair 18 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 43) 10 8 1 4 203
      masks018 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[203]!.signs[1]! = 1
    rw [holo_signs_code203]
    decide
  · exact Or.inl rfl

theorem holo_row_code203_index002 :
    HoloNaturalRow directData (203 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 203 2 1260 (sortPair 22 39) 1
  · change directData.holoMaps[203]!.pairNumbers[2]! = 1260
    rw [holo_numbers_code203]
    decide
  · exact row_decode_of_list_query directData 1260 (sortPair 22 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 39) 2 4 9 8 203
      masks022 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[203]!.signs[2]! = 1
    rw [holo_signs_code203]
    decide
  · exact Or.inl rfl

theorem holo_rows_code203 :
    ∀ i : Fin ((holoCoordinates directData).gram 203).dimension,
      HoloRowSound directData (203 : Fin 256) i := by
  apply holo_rows_of_natural directData 203 3 holo_dimension_code203
  intro j
  fin_cases j
  · exact holo_row_code203_index000
  · exact holo_row_code203_index001
  · exact holo_row_code203_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code203_index000 :
    MixedNaturalRow directData (203 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 203 0 982 (14,44) 1
  · change directData.mixedMaps[203]!.pairNumbers[0]! = 982
    rw [mixed_numbers_code203]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,44) 8 12 3 0 203
      masks014 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[203]!.signs[0]! = 1
    rw [mixed_signs_code203]
    decide
  · exact Or.inl rfl

theorem mixed_row_code203_index001 :
    MixedNaturalRow directData (203 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 203 1 1249 (18,43) 1
  · change directData.mixedMaps[203]!.pairNumbers[1]! = 1249
    rw [mixed_numbers_code203]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,43) 10 8 1 4 203
      masks018 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[203]!.signs[1]! = 1
    rw [mixed_signs_code203]
    decide
  · exact Or.inl rfl

theorem mixed_row_code203_index002 :
    MixedNaturalRow directData (203 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 203 2 1513 (22,39) 1
  · change directData.mixedMaps[203]!.pairNumbers[2]! = 1513
    rw [mixed_numbers_code203]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,39) 2 4 9 8 203
      masks022 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[203]!.signs[2]! = 1
    rw [mixed_signs_code203]
    decide
  · exact Or.inl rfl

theorem mixed_row_code203_index003 :
    MixedNaturalRow directData (203 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 203 3 2635 (39,22) 1
  · change directData.mixedMaps[203]!.pairNumbers[3]! = 2635
    rw [mixed_numbers_code203]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,22) 9 8 2 4 203
      masks039 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[203]!.signs[3]! = 1
    rw [mixed_signs_code203]
    decide
  · exact Or.inl rfl

theorem mixed_row_code203_index004 :
    MixedNaturalRow directData (203 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 203 4 2899 (43,18) 1
  · change directData.mixedMaps[203]!.pairNumbers[4]! = 2899
    rw [mixed_numbers_code203]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,18) 1 4 10 8 203
      masks043 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[203]!.signs[4]! = 1
    rw [mixed_signs_code203]
    decide
  · exact Or.inl rfl

theorem mixed_row_code203_index005 :
    MixedNaturalRow directData (203 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 203 5 2962 (44,14) 1
  · change directData.mixedMaps[203]!.pairNumbers[5]! = 2962
    rw [mixed_numbers_code203]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,14) 3 0 8 12 203
      masks044 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[203]!.signs[5]! = 1
    rw [mixed_signs_code203]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code203 :
    ∀ i : Fin ((mixedCoordinates directData).gram 203).dimension,
      MixedRowSound directData (203 : Fin 256) i := by
  apply mixed_rows_of_natural directData 203 6 mixed_dimension_code203
  intro j
  fin_cases j
  · exact mixed_row_code203_index000
  · exact mixed_row_code203_index001
  · exact mixed_row_code203_index002
  · exact mixed_row_code203_index003
  · exact mixed_row_code203_index004
  · exact mixed_row_code203_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
