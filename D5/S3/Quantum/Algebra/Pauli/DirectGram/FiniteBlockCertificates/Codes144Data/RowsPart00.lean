/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart00.holo_row_code144_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code144_index000 :
    HoloNaturalRow directData (144 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 144 0 60 (sortPair 0 60) 1
  · change directData.holoMaps[144]!.pairNumbers[0]! = 60
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 60 (sortPair 0 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 60) 0 0 0 9 144
      masks000 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[0]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index001 :
    HoloNaturalRow directData (144 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 144 1 252 (sortPair 3 57) 1
  · change directData.holoMaps[144]!.pairNumbers[1]! = 252
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 252 (sortPair 3 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 57) 0 8 0 1 144
      masks003 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[1]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index002 :
    HoloNaturalRow directData (144 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 144 2 502 (sortPair 7 61) 1
  · change directData.holoMaps[144]!.pairNumbers[2]! = 502
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 502 (sortPair 7 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 61) 4 8 4 1 144
      masks007 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[2]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index003 :
    HoloNaturalRow directData (144 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 144 3 733 (sortPair 11 62) 1
  · change directData.holoMaps[144]!.pairNumbers[3]! = 733
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 733 (sortPair 11 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 62) 4 12 4 5 144
      masks011 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[3]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index004 :
    HoloNaturalRow directData (144 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 144 4 948 (sortPair 15 63) 1
  · change directData.holoMaps[144]!.pairNumbers[4]! = 948
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 948 (sortPair 15 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 63) 0 12 0 5 144
      masks015 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[4]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index005 :
    HoloNaturalRow directData (144 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 144 5 1147 (sortPair 19 64) 1
  · change directData.holoMaps[144]!.pairNumbers[5]! = 1147
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1147 (sortPair 19 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 64) 2 8 2 1 144
      masks019 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[5]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index006 :
    HoloNaturalRow directData (144 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 144 6 1456 (sortPair 26 65) 1
  · change directData.holoMaps[144]!.pairNumbers[6]! = 1456
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1456 (sortPair 26 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 65) 2 10 2 3 144
      masks026 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[6]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index007 :
    HoloNaturalRow directData (144 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 144 7 1716 (sortPair 33 66) 1
  · change directData.holoMaps[144]!.pairNumbers[7]! = 1716
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1716 (sortPair 33 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 66) 0 10 0 3 144
      masks033 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[7]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index008 :
    HoloNaturalRow directData (144 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 144 8 189 (sortPair 2 58) (-1)
  · change directData.holoMaps[144]!.pairNumbers[8]! = 189
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 189 (sortPair 2 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 58) 8 8 8 1 144
      masks002 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[8]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index009 :
    HoloNaturalRow directData (144 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 144 9 125 (sortPair 1 59) (-1)
  · change directData.holoMaps[144]!.pairNumbers[9]! = 125
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 125 (sortPair 1 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 59) 8 0 8 9 144
      masks001 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[9]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index010 :
    HoloNaturalRow directData (144 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 144 10 1907 (sortPair 40 47) (-1)
  · change directData.holoMaps[144]!.pairNumbers[10]! = 1907
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1907 (sortPair 40 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 47) 1 8 1 1 144
      masks040 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[10]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index011 :
    HoloNaturalRow directData (144 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 144 11 1826 (sortPair 37 50) (-1)
  · change directData.holoMaps[144]!.pairNumbers[11]! = 1826
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1826 (sortPair 37 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 50) 1 0 1 9 144
      masks037 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[11]! = (-1)
    rw [holo_signs_code144]
    decide
  · exact Or.inr rfl

theorem holo_row_code144_index012 :
    HoloNaturalRow directData (144 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 144 12 1854 (sortPair 38 49) 1
  · change directData.holoMaps[144]!.pairNumbers[12]! = 1854
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1854 (sortPair 38 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 49) 9 0 9 9 144
      masks038 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[12]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_row_code144_index013 :
    HoloNaturalRow directData (144 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 144 13 1881 (sortPair 39 48) 1
  · change directData.holoMaps[144]!.pairNumbers[13]! = 1881
    rw [holo_numbers_code144]
    decide
  · exact row_decode_of_list_query directData 1881 (sortPair 39 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 48) 9 8 9 1 144
      masks039 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[144]!.signs[13]! = 1
    rw [holo_signs_code144]
    decide
  · exact Or.inl rfl

theorem holo_rows_code144 :
    ∀ i : Fin ((holoCoordinates directData).gram 144).dimension,
      HoloRowSound directData (144 : Fin 256) i := by
  apply holo_rows_of_natural directData 144 14 holo_dimension_code144
  intro j
  fin_cases j
  · exact holo_row_code144_index000
  · exact holo_row_code144_index001
  · exact holo_row_code144_index002
  · exact holo_row_code144_index003
  · exact holo_row_code144_index004
  · exact holo_row_code144_index005
  · exact holo_row_code144_index006
  · exact holo_row_code144_index007
  · exact holo_row_code144_index008
  · exact holo_row_code144_index009
  · exact holo_row_code144_index010
  · exact holo_row_code144_index011
  · exact holo_row_code144_index012
  · exact holo_row_code144_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code144_index000 :
    MixedNaturalRow directData (144 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 144 0 60 (0,60) 1
  · change directData.mixedMaps[144]!.pairNumbers[0]! = 60
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,60) 0 0 0 9 144
      masks000 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[0]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index001 :
    MixedNaturalRow directData (144 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 144 1 258 (3,57) 1
  · change directData.mixedMaps[144]!.pairNumbers[1]! = 258
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,57) 0 8 0 1 144
      masks003 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[1]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index002 :
    MixedNaturalRow directData (144 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 144 2 530 (7,61) 1
  · change directData.mixedMaps[144]!.pairNumbers[2]! = 530
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,61) 4 8 4 1 144
      masks007 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[2]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index003 :
    MixedNaturalRow directData (144 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 144 3 799 (11,62) 1
  · change directData.mixedMaps[144]!.pairNumbers[3]! = 799
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,62) 4 12 4 5 144
      masks011 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[3]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index004 :
    MixedNaturalRow directData (144 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 144 4 1068 (15,63) 1
  · change directData.mixedMaps[144]!.pairNumbers[4]! = 1068
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,63) 0 12 0 5 144
      masks015 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[4]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index005 :
    MixedNaturalRow directData (144 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 144 5 1337 (19,64) 1
  · change directData.mixedMaps[144]!.pairNumbers[5]! = 1337
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,64) 2 8 2 1 144
      masks019 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[5]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index006 :
    MixedNaturalRow directData (144 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 144 6 1807 (26,65) 1
  · change directData.mixedMaps[144]!.pairNumbers[6]! = 1807
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,65) 2 10 2 3 144
      masks026 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[6]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index007 :
    MixedNaturalRow directData (144 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 144 7 2277 (33,66) 1
  · change directData.mixedMaps[144]!.pairNumbers[7]! = 2277
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,66) 0 10 0 3 144
      masks033 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[7]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index008 :
    MixedNaturalRow directData (144 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 144 8 192 (2,58) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[8]! = 192
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,58) 8 8 8 1 144
      masks002 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[8]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index009 :
    MixedNaturalRow directData (144 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 144 9 126 (1,59) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[9]! = 126
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,59) 8 0 8 9 144
      masks001 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[9]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index010 :
    MixedNaturalRow directData (144 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 144 10 3822 (57,3) 1
  · change directData.mixedMaps[144]!.pairNumbers[10]! = 3822
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,3) 0 1 0 8 144
      masks057 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[10]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index011 :
    MixedNaturalRow directData (144 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 144 11 4094 (61,7) 1
  · change directData.mixedMaps[144]!.pairNumbers[11]! = 4094
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,7) 4 1 4 8 144
      masks061 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[11]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index012 :
    MixedNaturalRow directData (144 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 144 12 4165 (62,11) 1
  · change directData.mixedMaps[144]!.pairNumbers[12]! = 4165
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,11) 4 5 4 12 144
      masks062 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[12]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index013 :
    MixedNaturalRow directData (144 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 144 13 4236 (63,15) 1
  · change directData.mixedMaps[144]!.pairNumbers[13]! = 4236
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,15) 0 5 0 12 144
      masks063 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[13]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index014 :
    MixedNaturalRow directData (144 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 144 14 4307 (64,19) 1
  · change directData.mixedMaps[144]!.pairNumbers[14]! = 4307
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,19) 2 1 2 8 144
      masks064 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[14]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index015 :
    MixedNaturalRow directData (144 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 144 15 4381 (65,26) 1
  · change directData.mixedMaps[144]!.pairNumbers[15]! = 4381
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,26) 2 3 2 10 144
      masks065 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[15]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index016 :
    MixedNaturalRow directData (144 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 144 16 4455 (66,33) 1
  · change directData.mixedMaps[144]!.pairNumbers[16]! = 4455
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,33) 0 3 0 10 144
      masks066 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[16]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index017 :
    MixedNaturalRow directData (144 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 144 17 4020 (60,0) 1
  · change directData.mixedMaps[144]!.pairNumbers[17]! = 4020
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,0) 0 9 0 0 144
      masks060 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[17]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index018 :
    MixedNaturalRow directData (144 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 144 18 3954 (59,1) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[18]! = 3954
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,1) 8 9 8 0 144
      masks059 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[18]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index019 :
    MixedNaturalRow directData (144 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 144 19 3888 (58,2) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[19]! = 3888
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,2) 8 1 8 8 144
      masks058 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[19]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index020 :
    MixedNaturalRow directData (144 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 144 20 3189 (47,40) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[20]! = 3189
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,40) 1 1 1 8 144
      masks047 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[20]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index021 :
    MixedNaturalRow directData (144 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 144 21 3387 (50,37) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[21]! = 3387
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,37) 1 9 1 0 144
      masks050 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[21]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index022 :
    MixedNaturalRow directData (144 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 144 22 3321 (49,38) 1
  · change directData.mixedMaps[144]!.pairNumbers[22]! = 3321
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,38) 9 9 9 0 144
      masks049 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[22]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index023 :
    MixedNaturalRow directData (144 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 144 23 3255 (48,39) 1
  · change directData.mixedMaps[144]!.pairNumbers[23]! = 3255
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,39) 9 1 9 8 144
      masks048 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[23]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index024 :
    MixedNaturalRow directData (144 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 144 24 2529 (37,50) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[24]! = 2529
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,50) 1 0 1 9 144
      masks037 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[24]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index025 :
    MixedNaturalRow directData (144 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 144 25 2727 (40,47) (-1)
  · change directData.mixedMaps[144]!.pairNumbers[25]! = 2727
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,47) 1 8 1 1 144
      masks040 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[25]! = (-1)
    rw [mixed_signs_code144]
    decide
  · exact Or.inr rfl

theorem mixed_row_code144_index026 :
    MixedNaturalRow directData (144 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 144 26 2661 (39,48) 1
  · change directData.mixedMaps[144]!.pairNumbers[26]! = 2661
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,48) 9 8 9 1 144
      masks039 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[26]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_row_code144_index027 :
    MixedNaturalRow directData (144 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 144 27 2595 (38,49) 1
  · change directData.mixedMaps[144]!.pairNumbers[27]! = 2595
    rw [mixed_numbers_code144]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,49) 9 0 9 9 144
      masks038 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[144]!.signs[27]! = 1
    rw [mixed_signs_code144]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code144 :
    ∀ i : Fin ((mixedCoordinates directData).gram 144).dimension,
      MixedRowSound directData (144 : Fin 256) i := by
  apply mixed_rows_of_natural directData 144 28 mixed_dimension_code144
  intro j
  fin_cases j
  · exact mixed_row_code144_index000
  · exact mixed_row_code144_index001
  · exact mixed_row_code144_index002
  · exact mixed_row_code144_index003
  · exact mixed_row_code144_index004
  · exact mixed_row_code144_index005
  · exact mixed_row_code144_index006
  · exact mixed_row_code144_index007
  · exact mixed_row_code144_index008
  · exact mixed_row_code144_index009
  · exact mixed_row_code144_index010
  · exact mixed_row_code144_index011
  · exact mixed_row_code144_index012
  · exact mixed_row_code144_index013
  · exact mixed_row_code144_index014
  · exact mixed_row_code144_index015
  · exact mixed_row_code144_index016
  · exact mixed_row_code144_index017
  · exact mixed_row_code144_index018
  · exact mixed_row_code144_index019
  · exact mixed_row_code144_index020
  · exact mixed_row_code144_index021
  · exact mixed_row_code144_index022
  · exact mixed_row_code144_index023
  · exact mixed_row_code144_index024
  · exact mixed_row_code144_index025
  · exact mixed_row_code144_index026
  · exact mixed_row_code144_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
