/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart06.holo_row_code118_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code118_index000 :
    HoloNaturalRow directData (118 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 118 0 565 (sortPair 8 65) 1
  · change directData.holoMaps[118]!.pairNumbers[0]! = 565
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 565 (sortPair 8 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 65) 4 4 2 3 118
      masks008 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[0]! = 1
    rw [holo_signs_code118]
    decide
  · exact Or.inl rfl

theorem holo_row_code118_index001 :
    HoloNaturalRow directData (118 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 118 1 1327 (sortPair 23 62) 1
  · change directData.holoMaps[118]!.pairNumbers[1]! = 1327
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1327 (sortPair 23 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 62) 2 2 4 5 118
      masks023 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[1]! = 1
    rw [holo_signs_code118]
    decide
  · exact Or.inl rfl

theorem holo_row_code118_index002 :
    HoloNaturalRow directData (118 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 118 2 1527 (sortPair 28 57) 1
  · change directData.holoMaps[118]!.pairNumbers[2]! = 1527
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1527 (sortPair 28 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 57) 6 6 0 1 118
      masks028 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[2]! = 1
    rw [holo_signs_code118]
    decide
  · exact Or.inl rfl

theorem holo_row_code118_index003 :
    HoloNaturalRow directData (118 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 118 3 1494 (sortPair 27 63) (-1)
  · change directData.holoMaps[118]!.pairNumbers[3]! = 1494
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1494 (sortPair 27 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 63) 6 2 0 5 118
      masks027 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[3]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index004 :
    HoloNaturalRow directData (118 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 118 4 1569 (sortPair 29 61) (-1)
  · change directData.holoMaps[118]!.pairNumbers[4]! = 1569
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1569 (sortPair 29 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 61) 2 6 4 1 118
      masks029 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[4]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index005 :
    HoloNaturalRow directData (118 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 118 5 1242 (sortPair 21 66) (-1)
  · change directData.holoMaps[118]!.pairNumbers[5]! = 1242
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1242 (sortPair 21 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 66) 6 4 0 3 118
      masks021 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[5]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index006 :
    HoloNaturalRow directData (118 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 118 6 1779 (sortPair 35 64) (-1)
  · change directData.holoMaps[118]!.pairNumbers[6]! = 1779
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1779 (sortPair 35 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 64) 4 6 2 1 118
      masks035 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[6]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index007 :
    HoloNaturalRow directData (118 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 118 7 2032 (sortPair 45 52) (-1)
  · change directData.holoMaps[118]!.pairNumbers[7]! = 2032
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 2032 (sortPair 45 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 52) 3 2 5 5 118
      masks045 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[7]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_row_code118_index008 :
    HoloNaturalRow directData (118 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 118 8 1966 (sortPair 42 55) (-1)
  · change directData.holoMaps[118]!.pairNumbers[8]! = 1966
    rw [holo_numbers_code118]
    decide
  · exact row_decode_of_list_query directData 1966 (sortPair 42 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 55) 5 4 3 3 118
      masks042 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[118]!.signs[8]! = (-1)
    rw [holo_signs_code118]
    decide
  · exact Or.inr rfl

theorem holo_rows_code118 :
    ∀ i : Fin ((holoCoordinates directData).gram 118).dimension,
      HoloRowSound directData (118 : Fin 256) i := by
  apply holo_rows_of_natural directData 118 9 holo_dimension_code118
  intro j
  fin_cases j
  · exact holo_row_code118_index000
  · exact holo_row_code118_index001
  · exact holo_row_code118_index002
  · exact holo_row_code118_index003
  · exact holo_row_code118_index004
  · exact holo_row_code118_index005
  · exact holo_row_code118_index006
  · exact holo_row_code118_index007
  · exact holo_row_code118_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code118_index000 :
    MixedNaturalRow directData (118 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 118 0 601 (8,65) 1
  · change directData.mixedMaps[118]!.pairNumbers[0]! = 601
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,65) 4 4 2 3 118
      masks008 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[0]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index001 :
    MixedNaturalRow directData (118 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 118 1 1603 (23,62) 1
  · change directData.mixedMaps[118]!.pairNumbers[1]! = 1603
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,62) 2 2 4 5 118
      masks023 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[1]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index002 :
    MixedNaturalRow directData (118 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 118 2 1933 (28,57) 1
  · change directData.mixedMaps[118]!.pairNumbers[2]! = 1933
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,57) 6 6 0 1 118
      masks028 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[2]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index003 :
    MixedNaturalRow directData (118 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 118 3 1872 (27,63) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[3]! = 1872
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,63) 6 2 0 5 118
      masks027 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[3]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index004 :
    MixedNaturalRow directData (118 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 118 4 2004 (29,61) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[4]! = 2004
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,61) 2 6 4 1 118
      masks029 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[4]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index005 :
    MixedNaturalRow directData (118 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 118 5 1473 (21,66) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[5]! = 1473
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,66) 6 4 0 3 118
      masks021 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[5]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index006 :
    MixedNaturalRow directData (118 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 118 6 2409 (35,64) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[6]! = 2409
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,64) 4 6 2 1 118
      masks035 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[6]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index007 :
    MixedNaturalRow directData (118 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 118 7 3847 (57,28) 1
  · change directData.mixedMaps[118]!.pairNumbers[7]! = 3847
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,28) 0 1 6 6 118
      masks057 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[7]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index008 :
    MixedNaturalRow directData (118 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 118 8 4177 (62,23) 1
  · change directData.mixedMaps[118]!.pairNumbers[8]! = 4177
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,23) 4 5 2 2 118
      masks062 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[8]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index009 :
    MixedNaturalRow directData (118 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 118 9 4116 (61,29) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[9]! = 4116
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,29) 4 1 2 6 118
      masks061 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[9]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index010 :
    MixedNaturalRow directData (118 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 118 10 4248 (63,27) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[10]! = 4248
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,27) 0 5 6 2 118
      masks063 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[10]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index011 :
    MixedNaturalRow directData (118 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 118 11 4363 (65,8) 1
  · change directData.mixedMaps[118]!.pairNumbers[11]! = 4363
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,8) 2 3 4 4 118
      masks065 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[11]! = 1
    rw [mixed_signs_code118]
    decide
  · exact Or.inl rfl

theorem mixed_row_code118_index012 :
    MixedNaturalRow directData (118 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 118 12 4323 (64,35) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[12]! = 4323
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,35) 2 1 4 6 118
      masks064 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[12]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index013 :
    MixedNaturalRow directData (118 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 118 13 4443 (66,21) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[13]! = 4443
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,21) 0 3 6 4 118
      masks066 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[13]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index014 :
    MixedNaturalRow directData (118 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 118 14 3529 (52,45) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[14]! = 3529
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,45) 5 5 3 2 118
      masks052 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[14]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index015 :
    MixedNaturalRow directData (118 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 118 15 3727 (55,42) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[15]! = 3727
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,42) 3 3 5 4 118
      masks055 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[15]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index016 :
    MixedNaturalRow directData (118 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 118 16 2869 (42,55) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[16]! = 2869
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,55) 5 4 3 3 118
      masks042 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[16]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_row_code118_index017 :
    MixedNaturalRow directData (118 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 118 17 3067 (45,52) (-1)
  · change directData.mixedMaps[118]!.pairNumbers[17]! = 3067
    rw [mixed_numbers_code118]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,52) 3 2 5 5 118
      masks045 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[118]!.signs[17]! = (-1)
    rw [mixed_signs_code118]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code118 :
    ∀ i : Fin ((mixedCoordinates directData).gram 118).dimension,
      MixedRowSound directData (118 : Fin 256) i := by
  apply mixed_rows_of_natural directData 118 18 mixed_dimension_code118
  intro j
  fin_cases j
  · exact mixed_row_code118_index000
  · exact mixed_row_code118_index001
  · exact mixed_row_code118_index002
  · exact mixed_row_code118_index003
  · exact mixed_row_code118_index004
  · exact mixed_row_code118_index005
  · exact mixed_row_code118_index006
  · exact mixed_row_code118_index007
  · exact mixed_row_code118_index008
  · exact mixed_row_code118_index009
  · exact mixed_row_code118_index010
  · exact mixed_row_code118_index011
  · exact mixed_row_code118_index012
  · exact mixed_row_code118_index013
  · exact mixed_row_code118_index014
  · exact mixed_row_code118_index015
  · exact mixed_row_code118_index016
  · exact mixed_row_code118_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
