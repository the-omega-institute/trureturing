/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart06.holo_row_code150_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code150_index000 :
    HoloNaturalRow directData (150 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 150 0 505 (sortPair 7 64) 1
  · change directData.holoMaps[150]!.pairNumbers[0]! = 505
    rw [holo_numbers_code150]
    decide
  · exact row_decode_of_list_query directData 505 (sortPair 7 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 64) 4 8 2 1 150
      masks007 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[150]!.signs[0]! = 1
    rw [holo_signs_code150]
    decide
  · exact Or.inl rfl

theorem holo_row_code150_index001 :
    HoloNaturalRow directData (150 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 150 1 1144 (sortPair 19 61) 1
  · change directData.holoMaps[150]!.pairNumbers[1]! = 1144
    rw [holo_numbers_code150]
    decide
  · exact row_decode_of_list_query directData 1144 (sortPair 19 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 61) 2 8 4 1 150
      masks019 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[150]!.signs[1]! = 1
    rw [holo_signs_code150]
    decide
  · exact Or.inl rfl

theorem holo_row_code150_index002 :
    HoloNaturalRow directData (150 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 150 2 1190 (sortPair 20 60) 1
  · change directData.holoMaps[150]!.pairNumbers[2]! = 1190
    rw [holo_numbers_code150]
    decide
  · exact row_decode_of_list_query directData 1190 (sortPair 20 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 60) 6 0 0 9 150
      masks020 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[150]!.signs[2]! = 1
    rw [holo_signs_code150]
    decide
  · exact Or.inl rfl

theorem holo_rows_code150 :
    ∀ i : Fin ((holoCoordinates directData).gram 150).dimension,
      HoloRowSound directData (150 : Fin 256) i := by
  apply holo_rows_of_natural directData 150 3 holo_dimension_code150
  intro j
  fin_cases j
  · exact holo_row_code150_index000
  · exact holo_row_code150_index001
  · exact holo_row_code150_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code150_index000 :
    MixedNaturalRow directData (150 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 150 0 533 (7,64) 1
  · change directData.mixedMaps[150]!.pairNumbers[0]! = 533
    rw [mixed_numbers_code150]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,64) 4 8 2 1 150
      masks007 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[150]!.signs[0]! = 1
    rw [mixed_signs_code150]
    decide
  · exact Or.inl rfl

theorem mixed_row_code150_index001 :
    MixedNaturalRow directData (150 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 150 1 1334 (19,61) 1
  · change directData.mixedMaps[150]!.pairNumbers[1]! = 1334
    rw [mixed_numbers_code150]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,61) 2 8 4 1 150
      masks019 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[150]!.signs[1]! = 1
    rw [mixed_signs_code150]
    decide
  · exact Or.inl rfl

theorem mixed_row_code150_index002 :
    MixedNaturalRow directData (150 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 150 2 1400 (20,60) 1
  · change directData.mixedMaps[150]!.pairNumbers[2]! = 1400
    rw [mixed_numbers_code150]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,60) 6 0 0 9 150
      masks020 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[150]!.signs[2]! = 1
    rw [mixed_signs_code150]
    decide
  · exact Or.inl rfl

theorem mixed_row_code150_index003 :
    MixedNaturalRow directData (150 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 150 3 4040 (60,20) 1
  · change directData.mixedMaps[150]!.pairNumbers[3]! = 4040
    rw [mixed_numbers_code150]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,20) 0 9 6 0 150
      masks060 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[150]!.signs[3]! = 1
    rw [mixed_signs_code150]
    decide
  · exact Or.inl rfl

theorem mixed_row_code150_index004 :
    MixedNaturalRow directData (150 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 150 4 4106 (61,19) 1
  · change directData.mixedMaps[150]!.pairNumbers[4]! = 4106
    rw [mixed_numbers_code150]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,19) 4 1 2 8 150
      masks061 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[150]!.signs[4]! = 1
    rw [mixed_signs_code150]
    decide
  · exact Or.inl rfl

theorem mixed_row_code150_index005 :
    MixedNaturalRow directData (150 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 150 5 4295 (64,7) 1
  · change directData.mixedMaps[150]!.pairNumbers[5]! = 4295
    rw [mixed_numbers_code150]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,7) 2 1 4 8 150
      masks064 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[150]!.signs[5]! = 1
    rw [mixed_signs_code150]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code150 :
    ∀ i : Fin ((mixedCoordinates directData).gram 150).dimension,
      MixedRowSound directData (150 : Fin 256) i := by
  apply mixed_rows_of_natural directData 150 6 mixed_dimension_code150
  intro j
  fin_cases j
  · exact mixed_row_code150_index000
  · exact mixed_row_code150_index001
  · exact mixed_row_code150_index002
  · exact mixed_row_code150_index003
  · exact mixed_row_code150_index004
  · exact mixed_row_code150_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
