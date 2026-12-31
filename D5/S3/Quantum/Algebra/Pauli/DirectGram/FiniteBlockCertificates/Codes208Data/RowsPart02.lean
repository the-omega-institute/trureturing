/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart02.holo_row_code210_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code210_index000 :
    HoloNaturalRow directData (210 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 210 0 949 (sortPair 15 64) 1
  · change directData.holoMaps[210]!.pairNumbers[0]! = 949
    rw [holo_numbers_code210]
    decide
  · exact row_decode_of_list_query directData 949 (sortPair 15 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 64) 0 12 2 1 210
      masks015 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[210]!.signs[0]! = 1
    rw [holo_signs_code210]
    decide
  · exact Or.inl rfl

theorem holo_row_code210_index001 :
    HoloNaturalRow directData (210 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 210 1 1146 (sortPair 19 63) 1
  · change directData.holoMaps[210]!.pairNumbers[1]! = 1146
    rw [holo_numbers_code210]
    decide
  · exact row_decode_of_list_query directData 1146 (sortPair 19 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 63) 2 8 0 5 210
      masks019 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[210]!.signs[1]! = 1
    rw [holo_signs_code210]
    decide
  · exact Or.inl rfl

theorem holo_row_code210_index002 :
    HoloNaturalRow directData (210 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 210 2 1281 (sortPair 22 60) 1
  · change directData.holoMaps[210]!.pairNumbers[2]! = 1281
    rw [holo_numbers_code210]
    decide
  · exact row_decode_of_list_query directData 1281 (sortPair 22 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 60) 2 4 0 9 210
      masks022 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[210]!.signs[2]! = 1
    rw [holo_signs_code210]
    decide
  · exact Or.inl rfl

theorem holo_rows_code210 :
    ∀ i : Fin ((holoCoordinates directData).gram 210).dimension,
      HoloRowSound directData (210 : Fin 256) i := by
  apply holo_rows_of_natural directData 210 3 holo_dimension_code210
  intro j
  fin_cases j
  · exact holo_row_code210_index000
  · exact holo_row_code210_index001
  · exact holo_row_code210_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code210_index000 :
    MixedNaturalRow directData (210 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 210 0 1069 (15,64) 1
  · change directData.mixedMaps[210]!.pairNumbers[0]! = 1069
    rw [mixed_numbers_code210]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,64) 0 12 2 1 210
      masks015 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[210]!.signs[0]! = 1
    rw [mixed_signs_code210]
    decide
  · exact Or.inl rfl

theorem mixed_row_code210_index001 :
    MixedNaturalRow directData (210 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 210 1 1336 (19,63) 1
  · change directData.mixedMaps[210]!.pairNumbers[1]! = 1336
    rw [mixed_numbers_code210]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,63) 2 8 0 5 210
      masks019 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[210]!.signs[1]! = 1
    rw [mixed_signs_code210]
    decide
  · exact Or.inl rfl

theorem mixed_row_code210_index002 :
    MixedNaturalRow directData (210 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 210 2 1534 (22,60) 1
  · change directData.mixedMaps[210]!.pairNumbers[2]! = 1534
    rw [mixed_numbers_code210]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,60) 2 4 0 9 210
      masks022 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[210]!.signs[2]! = 1
    rw [mixed_signs_code210]
    decide
  · exact Or.inl rfl

theorem mixed_row_code210_index003 :
    MixedNaturalRow directData (210 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 210 3 4042 (60,22) 1
  · change directData.mixedMaps[210]!.pairNumbers[3]! = 4042
    rw [mixed_numbers_code210]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,22) 0 9 2 4 210
      masks060 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[210]!.signs[3]! = 1
    rw [mixed_signs_code210]
    decide
  · exact Or.inl rfl

theorem mixed_row_code210_index004 :
    MixedNaturalRow directData (210 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 210 4 4240 (63,19) 1
  · change directData.mixedMaps[210]!.pairNumbers[4]! = 4240
    rw [mixed_numbers_code210]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,19) 0 5 2 8 210
      masks063 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[210]!.signs[4]! = 1
    rw [mixed_signs_code210]
    decide
  · exact Or.inl rfl

theorem mixed_row_code210_index005 :
    MixedNaturalRow directData (210 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 210 5 4303 (64,15) 1
  · change directData.mixedMaps[210]!.pairNumbers[5]! = 4303
    rw [mixed_numbers_code210]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,15) 2 1 0 12 210
      masks064 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[210]!.signs[5]! = 1
    rw [mixed_signs_code210]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code210 :
    ∀ i : Fin ((mixedCoordinates directData).gram 210).dimension,
      MixedRowSound directData (210 : Fin 256) i := by
  apply mixed_rows_of_natural directData 210 6 mixed_dimension_code210
  intro j
  fin_cases j
  · exact mixed_row_code210_index000
  · exact mixed_row_code210_index001
  · exact mixed_row_code210_index002
  · exact mixed_row_code210_index003
  · exact mixed_row_code210_index004
  · exact mixed_row_code210_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
