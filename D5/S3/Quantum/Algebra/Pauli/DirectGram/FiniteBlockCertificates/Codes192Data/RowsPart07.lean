/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart07.holo_row_code199_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code199_index000 :
    HoloNaturalRow directData (199 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 199 0 715 (sortPair 11 44) 1
  · change directData.holoMaps[199]!.pairNumbers[0]! = 715
    rw [holo_numbers_code199]
    decide
  · exact row_decode_of_list_query directData 715 (sortPair 11 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 44) 4 12 3 0 199
      masks011 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[199]!.signs[0]! = 1
    rw [holo_signs_code199]
    decide
  · exact Or.inl rfl

theorem holo_row_code199_index001 :
    HoloNaturalRow directData (199 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 199 1 1125 (sortPair 19 42) 1
  · change directData.holoMaps[199]!.pairNumbers[1]! = 1125
    rw [holo_numbers_code199]
    decide
  · exact row_decode_of_list_query directData 1125 (sortPair 19 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 42) 2 8 5 4 199
      masks019 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[199]!.signs[1]! = 1
    rw [holo_signs_code199]
    decide
  · exact Or.inl rfl

theorem holo_row_code199_index002 :
    HoloNaturalRow directData (199 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 199 2 1216 (sortPair 21 40) 1
  · change directData.holoMaps[199]!.pairNumbers[2]! = 1216
    rw [holo_numbers_code199]
    decide
  · exact row_decode_of_list_query directData 1216 (sortPair 21 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 40) 6 4 1 8 199
      masks021 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[199]!.signs[2]! = 1
    rw [holo_signs_code199]
    decide
  · exact Or.inl rfl

theorem holo_rows_code199 :
    ∀ i : Fin ((holoCoordinates directData).gram 199).dimension,
      HoloRowSound directData (199 : Fin 256) i := by
  apply holo_rows_of_natural directData 199 3 holo_dimension_code199
  intro j
  fin_cases j
  · exact holo_row_code199_index000
  · exact holo_row_code199_index001
  · exact holo_row_code199_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code199_index000 :
    MixedNaturalRow directData (199 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 199 0 781 (11,44) 1
  · change directData.mixedMaps[199]!.pairNumbers[0]! = 781
    rw [mixed_numbers_code199]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,44) 4 12 3 0 199
      masks011 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[199]!.signs[0]! = 1
    rw [mixed_signs_code199]
    decide
  · exact Or.inl rfl

theorem mixed_row_code199_index001 :
    MixedNaturalRow directData (199 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 199 1 1315 (19,42) 1
  · change directData.mixedMaps[199]!.pairNumbers[1]! = 1315
    rw [mixed_numbers_code199]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,42) 2 8 5 4 199
      masks019 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[199]!.signs[1]! = 1
    rw [mixed_signs_code199]
    decide
  · exact Or.inl rfl

theorem mixed_row_code199_index002 :
    MixedNaturalRow directData (199 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 199 2 1447 (21,40) 1
  · change directData.mixedMaps[199]!.pairNumbers[2]! = 1447
    rw [mixed_numbers_code199]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,40) 6 4 1 8 199
      masks021 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[199]!.signs[2]! = 1
    rw [mixed_signs_code199]
    decide
  · exact Or.inl rfl

theorem mixed_row_code199_index003 :
    MixedNaturalRow directData (199 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 199 3 2701 (40,21) 1
  · change directData.mixedMaps[199]!.pairNumbers[3]! = 2701
    rw [mixed_numbers_code199]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,21) 1 8 6 4 199
      masks040 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[199]!.signs[3]! = 1
    rw [mixed_signs_code199]
    decide
  · exact Or.inl rfl

theorem mixed_row_code199_index004 :
    MixedNaturalRow directData (199 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 199 4 2833 (42,19) 1
  · change directData.mixedMaps[199]!.pairNumbers[4]! = 2833
    rw [mixed_numbers_code199]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,19) 5 4 2 8 199
      masks042 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[199]!.signs[4]! = 1
    rw [mixed_signs_code199]
    decide
  · exact Or.inl rfl

theorem mixed_row_code199_index005 :
    MixedNaturalRow directData (199 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 199 5 2959 (44,11) 1
  · change directData.mixedMaps[199]!.pairNumbers[5]! = 2959
    rw [mixed_numbers_code199]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,11) 3 0 4 12 199
      masks044 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[199]!.signs[5]! = 1
    rw [mixed_signs_code199]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code199 :
    ∀ i : Fin ((mixedCoordinates directData).gram 199).dimension,
      MixedRowSound directData (199 : Fin 256) i := by
  apply mixed_rows_of_natural directData 199 6 mixed_dimension_code199
  intro j
  fin_cases j
  · exact mixed_row_code199_index000
  · exact mixed_row_code199_index001
  · exact mixed_row_code199_index002
  · exact mixed_row_code199_index003
  · exact mixed_row_code199_index004
  · exact mixed_row_code199_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
