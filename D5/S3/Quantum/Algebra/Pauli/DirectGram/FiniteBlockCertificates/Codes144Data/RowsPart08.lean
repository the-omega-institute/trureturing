/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart08
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart08.holo_row_code152_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code152_index000 :
    HoloNaturalRow directData (152 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 152 0 59 (sortPair 0 59) 1
  · change directData.holoMaps[152]!.pairNumbers[0]! = 59
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 59 (sortPair 0 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 59) 0 0 8 9 152
      masks000 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[0]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index001 :
    HoloNaturalRow directData (152 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 152 1 188 (sortPair 2 57) 1
  · change directData.holoMaps[152]!.pairNumbers[1]! = 188
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 188 (sortPair 2 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 57) 8 8 0 1 152
      masks002 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[1]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index002 :
    HoloNaturalRow directData (152 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 152 2 442 (sortPair 6 61) 1
  · change directData.holoMaps[152]!.pairNumbers[2]! = 442
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 442 (sortPair 6 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 61) 12 8 4 1 152
      masks006 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[2]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index003 :
    HoloNaturalRow directData (152 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 152 3 677 (sortPair 10 62) 1
  · change directData.holoMaps[152]!.pairNumbers[3]! = 677
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 677 (sortPair 10 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 62) 12 12 4 5 152
      masks010 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[3]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index004 :
    HoloNaturalRow directData (152 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 152 4 896 (sortPair 14 63) 1
  · change directData.holoMaps[152]!.pairNumbers[4]! = 896
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 896 (sortPair 14 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 63) 8 12 0 5 152
      masks014 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[4]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index005 :
    HoloNaturalRow directData (152 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 152 5 1099 (sortPair 18 64) 1
  · change directData.holoMaps[152]!.pairNumbers[5]! = 1099
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1099 (sortPair 18 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 64) 10 8 2 1 152
      masks018 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[5]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index006 :
    HoloNaturalRow directData (152 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 152 6 1415 (sortPair 25 65) 1
  · change directData.holoMaps[152]!.pairNumbers[6]! = 1415
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1415 (sortPair 25 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 65) 10 10 2 3 152
      masks025 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[6]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index007 :
    HoloNaturalRow directData (152 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 152 7 1682 (sortPair 32 66) 1
  · change directData.holoMaps[152]!.pairNumbers[7]! = 1682
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1682 (sortPair 32 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 66) 8 10 0 3 152
      masks032 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[7]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index008 :
    HoloNaturalRow directData (152 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 152 8 126 (sortPair 1 60) (-1)
  · change directData.holoMaps[152]!.pairNumbers[8]! = 126
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 126 (sortPair 1 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 60) 8 0 0 9 152
      masks001 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[8]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index009 :
    HoloNaturalRow directData (152 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 152 9 253 (sortPair 3 58) (-1)
  · change directData.holoMaps[152]!.pairNumbers[9]! = 253
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 253 (sortPair 3 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 58) 0 8 8 1 152
      masks003 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[9]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index010 :
    HoloNaturalRow directData (152 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 152 10 1880 (sortPair 39 47) (-1)
  · change directData.holoMaps[152]!.pairNumbers[10]! = 1880
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1880 (sortPair 39 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 39 47) 9 8 1 1 152
      masks039 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[10]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index011 :
    HoloNaturalRow directData (152 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 152 11 1825 (sortPair 37 49) (-1)
  · change directData.holoMaps[152]!.pairNumbers[11]! = 1825
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1825 (sortPair 37 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 49) 1 0 9 9 152
      masks037 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[11]! = (-1)
    rw [holo_signs_code152]
    decide
  · exact Or.inr rfl

theorem holo_row_code152_index012 :
    HoloNaturalRow directData (152 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 152 12 1908 (sortPair 40 48) 1
  · change directData.holoMaps[152]!.pairNumbers[12]! = 1908
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1908 (sortPair 40 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 48) 1 8 9 1 152
      masks040 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[12]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_row_code152_index013 :
    HoloNaturalRow directData (152 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 152 13 1855 (sortPair 38 50) 1
  · change directData.holoMaps[152]!.pairNumbers[13]! = 1855
    rw [holo_numbers_code152]
    decide
  · exact row_decode_of_list_query directData 1855 (sortPair 38 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 38 50) 9 0 1 9 152
      masks038 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[152]!.signs[13]! = 1
    rw [holo_signs_code152]
    decide
  · exact Or.inl rfl

theorem holo_rows_code152 :
    ∀ i : Fin ((holoCoordinates directData).gram 152).dimension,
      HoloRowSound directData (152 : Fin 256) i := by
  apply holo_rows_of_natural directData 152 14 holo_dimension_code152
  intro j
  fin_cases j
  · exact holo_row_code152_index000
  · exact holo_row_code152_index001
  · exact holo_row_code152_index002
  · exact holo_row_code152_index003
  · exact holo_row_code152_index004
  · exact holo_row_code152_index005
  · exact holo_row_code152_index006
  · exact holo_row_code152_index007
  · exact holo_row_code152_index008
  · exact holo_row_code152_index009
  · exact holo_row_code152_index010
  · exact holo_row_code152_index011
  · exact holo_row_code152_index012
  · exact holo_row_code152_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code152_index000 :
    MixedNaturalRow directData (152 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 152 0 59 (0,59) 1
  · change directData.mixedMaps[152]!.pairNumbers[0]! = 59
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,59) 0 0 8 9 152
      masks000 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[0]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index001 :
    MixedNaturalRow directData (152 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 152 1 191 (2,57) 1
  · change directData.mixedMaps[152]!.pairNumbers[1]! = 191
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,57) 8 8 0 1 152
      masks002 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[1]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index002 :
    MixedNaturalRow directData (152 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 152 2 463 (6,61) 1
  · change directData.mixedMaps[152]!.pairNumbers[2]! = 463
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,61) 12 8 4 1 152
      masks006 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[2]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index003 :
    MixedNaturalRow directData (152 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 152 3 732 (10,62) 1
  · change directData.mixedMaps[152]!.pairNumbers[3]! = 732
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,62) 12 12 4 5 152
      masks010 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[3]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index004 :
    MixedNaturalRow directData (152 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 152 4 1001 (14,63) 1
  · change directData.mixedMaps[152]!.pairNumbers[4]! = 1001
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,63) 8 12 0 5 152
      masks014 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[4]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index005 :
    MixedNaturalRow directData (152 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 152 5 1270 (18,64) 1
  · change directData.mixedMaps[152]!.pairNumbers[5]! = 1270
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,64) 10 8 2 1 152
      masks018 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[5]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index006 :
    MixedNaturalRow directData (152 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 152 6 1740 (25,65) 1
  · change directData.mixedMaps[152]!.pairNumbers[6]! = 1740
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,65) 10 10 2 3 152
      masks025 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[6]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index007 :
    MixedNaturalRow directData (152 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 152 7 2210 (32,66) 1
  · change directData.mixedMaps[152]!.pairNumbers[7]! = 2210
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,66) 8 10 0 3 152
      masks032 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[7]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index008 :
    MixedNaturalRow directData (152 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 152 8 127 (1,60) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[8]! = 127
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,60) 8 0 0 9 152
      masks001 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[8]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index009 :
    MixedNaturalRow directData (152 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 152 9 259 (3,58) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[9]! = 259
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,58) 0 8 8 1 152
      masks003 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[9]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index010 :
    MixedNaturalRow directData (152 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 152 10 3821 (57,2) 1
  · change directData.mixedMaps[152]!.pairNumbers[10]! = 3821
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,2) 0 1 8 8 152
      masks057 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[10]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index011 :
    MixedNaturalRow directData (152 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 152 11 4093 (61,6) 1
  · change directData.mixedMaps[152]!.pairNumbers[11]! = 4093
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,6) 4 1 12 8 152
      masks061 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[11]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index012 :
    MixedNaturalRow directData (152 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 152 12 4164 (62,10) 1
  · change directData.mixedMaps[152]!.pairNumbers[12]! = 4164
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,10) 4 5 12 12 152
      masks062 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[12]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index013 :
    MixedNaturalRow directData (152 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 152 13 4235 (63,14) 1
  · change directData.mixedMaps[152]!.pairNumbers[13]! = 4235
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,14) 0 5 8 12 152
      masks063 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[13]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index014 :
    MixedNaturalRow directData (152 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 152 14 4306 (64,18) 1
  · change directData.mixedMaps[152]!.pairNumbers[14]! = 4306
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,18) 2 1 10 8 152
      masks064 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[14]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index015 :
    MixedNaturalRow directData (152 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 152 15 4380 (65,25) 1
  · change directData.mixedMaps[152]!.pairNumbers[15]! = 4380
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,25) 2 3 10 10 152
      masks065 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[15]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index016 :
    MixedNaturalRow directData (152 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 152 16 4454 (66,32) 1
  · change directData.mixedMaps[152]!.pairNumbers[16]! = 4454
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,32) 0 3 8 10 152
      masks066 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[16]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index017 :
    MixedNaturalRow directData (152 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 152 17 3953 (59,0) 1
  · change directData.mixedMaps[152]!.pairNumbers[17]! = 3953
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,0) 8 9 0 0 152
      masks059 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[17]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index018 :
    MixedNaturalRow directData (152 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 152 18 3889 (58,3) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[18]! = 3889
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,3) 8 1 0 8 152
      masks058 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[18]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index019 :
    MixedNaturalRow directData (152 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 152 19 4021 (60,1) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[19]! = 4021
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,1) 0 9 8 0 152
      masks060 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[19]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index020 :
    MixedNaturalRow directData (152 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 152 20 3188 (47,39) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[20]! = 3188
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,39) 1 1 9 8 152
      masks047 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[20]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index021 :
    MixedNaturalRow directData (152 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 152 21 3320 (49,37) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[21]! = 3320
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,37) 9 9 1 0 152
      masks049 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[21]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index022 :
    MixedNaturalRow directData (152 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 152 22 3256 (48,40) 1
  · change directData.mixedMaps[152]!.pairNumbers[22]! = 3256
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,40) 9 1 1 8 152
      masks048 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[22]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index023 :
    MixedNaturalRow directData (152 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 152 23 3388 (50,38) 1
  · change directData.mixedMaps[152]!.pairNumbers[23]! = 3388
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,38) 1 9 9 0 152
      masks050 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[23]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index024 :
    MixedNaturalRow directData (152 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 152 24 2528 (37,49) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[24]! = 2528
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,49) 1 0 9 9 152
      masks037 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[24]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index025 :
    MixedNaturalRow directData (152 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 152 25 2660 (39,47) (-1)
  · change directData.mixedMaps[152]!.pairNumbers[25]! = 2660
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,47) 9 8 1 1 152
      masks039 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[25]! = (-1)
    rw [mixed_signs_code152]
    decide
  · exact Or.inr rfl

theorem mixed_row_code152_index026 :
    MixedNaturalRow directData (152 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 152 26 2596 (38,50) 1
  · change directData.mixedMaps[152]!.pairNumbers[26]! = 2596
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,50) 9 0 1 9 152
      masks038 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[26]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_row_code152_index027 :
    MixedNaturalRow directData (152 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 152 27 2728 (40,48) 1
  · change directData.mixedMaps[152]!.pairNumbers[27]! = 2728
    rw [mixed_numbers_code152]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,48) 1 8 9 1 152
      masks040 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[152]!.signs[27]! = 1
    rw [mixed_signs_code152]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code152 :
    ∀ i : Fin ((mixedCoordinates directData).gram 152).dimension,
      MixedRowSound directData (152 : Fin 256) i := by
  apply mixed_rows_of_natural directData 152 28 mixed_dimension_code152
  intro j
  fin_cases j
  · exact mixed_row_code152_index000
  · exact mixed_row_code152_index001
  · exact mixed_row_code152_index002
  · exact mixed_row_code152_index003
  · exact mixed_row_code152_index004
  · exact mixed_row_code152_index005
  · exact mixed_row_code152_index006
  · exact mixed_row_code152_index007
  · exact mixed_row_code152_index008
  · exact mixed_row_code152_index009
  · exact mixed_row_code152_index010
  · exact mixed_row_code152_index011
  · exact mixed_row_code152_index012
  · exact mixed_row_code152_index013
  · exact mixed_row_code152_index014
  · exact mixed_row_code152_index015
  · exact mixed_row_code152_index016
  · exact mixed_row_code152_index017
  · exact mixed_row_code152_index018
  · exact mixed_row_code152_index019
  · exact mixed_row_code152_index020
  · exact mixed_row_code152_index021
  · exact mixed_row_code152_index022
  · exact mixed_row_code152_index023
  · exact mixed_row_code152_index024
  · exact mixed_row_code152_index025
  · exact mixed_row_code152_index026
  · exact mixed_row_code152_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
