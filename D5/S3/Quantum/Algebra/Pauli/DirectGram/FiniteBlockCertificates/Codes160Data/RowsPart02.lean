/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart02.holo_row_code162_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code162_index000 :
    HoloNaturalRow directData (162 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 162 0 26 (sortPair 0 26) 1
  · change directData.holoMaps[162]!.pairNumbers[0]! = 26
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 26 (sortPair 0 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 26) 0 0 2 10 162
      masks000 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[0]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index001 :
    HoloNaturalRow directData (162 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 162 1 218 (sortPair 3 23) 1
  · change directData.holoMaps[162]!.pairNumbers[1]! = 218
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 218 (sortPair 3 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 23) 0 8 2 2 162
      masks003 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[1]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index002 :
    HoloNaturalRow directData (162 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 162 2 468 (sortPair 7 27) 1
  · change directData.holoMaps[162]!.pairNumbers[2]! = 468
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 468 (sortPair 7 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 27) 4 8 6 2 162
      masks007 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[2]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index003 :
    HoloNaturalRow directData (162 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 162 3 699 (sortPair 11 28) 1
  · change directData.holoMaps[162]!.pairNumbers[3]! = 699
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 699 (sortPair 11 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 28) 4 12 6 6 162
      masks011 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[3]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index004 :
    HoloNaturalRow directData (162 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 162 4 914 (sortPair 15 29) 1
  · change directData.holoMaps[162]!.pairNumbers[4]! = 914
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 914 (sortPair 15 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 29) 0 12 2 6 162
      masks015 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[4]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index005 :
    HoloNaturalRow directData (162 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 162 5 1905 (sortPair 40 45) 1
  · change directData.holoMaps[162]!.pairNumbers[5]! = 1905
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1905 (sortPair 40 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 45) 1 8 3 2 162
      masks040 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[5]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index006 :
    HoloNaturalRow directData (162 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 162 6 2130 (sortPair 50 55) 1
  · change directData.holoMaps[162]!.pairNumbers[6]! = 2130
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 2130 (sortPair 50 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 55) 1 9 3 3 162
      masks050 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[6]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index007 :
    HoloNaturalRow directData (162 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 162 7 2255 (sortPair 60 65) 1
  · change directData.holoMaps[162]!.pairNumbers[7]! = 2255
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 2255 (sortPair 60 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 60 65) 0 9 2 3 162
      masks060 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[7]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index008 :
    HoloNaturalRow directData (162 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 162 8 155 (sortPair 2 24) (-1)
  · change directData.holoMaps[162]!.pairNumbers[8]! = 155
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 155 (sortPair 2 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 24) 8 8 10 2 162
      masks002 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[8]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index009 :
    HoloNaturalRow directData (162 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 162 9 91 (sortPair 1 25) (-1)
  · change directData.holoMaps[162]!.pairNumbers[9]! = 91
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 91 (sortPair 1 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 25) 8 0 10 10 162
      masks001 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[9]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index010 :
    HoloNaturalRow directData (162 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 162 10 969 (sortPair 16 33) (-1)
  · change directData.holoMaps[162]!.pairNumbers[10]! = 969
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 969 (sortPair 16 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 33) 2 0 0 10 162
      masks016 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[10]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index011 :
    HoloNaturalRow directData (162 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 162 11 1113 (sortPair 19 30) (-1)
  · change directData.holoMaps[162]!.pairNumbers[11]! = 1113
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1113 (sortPair 19 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 30) 2 8 0 2 162
      masks019 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[11]! = (-1)
    rw [holo_signs_code162]
    decide
  · exact Or.inr rfl

theorem holo_row_code162_index012 :
    HoloNaturalRow directData (162 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 162 12 1066 (sortPair 18 31) 1
  · change directData.holoMaps[162]!.pairNumbers[12]! = 1066
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1066 (sortPair 18 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 31) 10 8 8 2 162
      masks018 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[12]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_row_code162_index013 :
    HoloNaturalRow directData (162 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 162 13 1018 (sortPair 17 32) 1
  · change directData.holoMaps[162]!.pairNumbers[13]! = 1018
    rw [holo_numbers_code162]
    decide
  · exact row_decode_of_list_query directData 1018 (sortPair 17 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 32) 10 0 8 10 162
      masks017 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[162]!.signs[13]! = 1
    rw [holo_signs_code162]
    decide
  · exact Or.inl rfl

theorem holo_rows_code162 :
    ∀ i : Fin ((holoCoordinates directData).gram 162).dimension,
      HoloRowSound directData (162 : Fin 256) i := by
  apply holo_rows_of_natural directData 162 14 holo_dimension_code162
  intro j
  fin_cases j
  · exact holo_row_code162_index000
  · exact holo_row_code162_index001
  · exact holo_row_code162_index002
  · exact holo_row_code162_index003
  · exact holo_row_code162_index004
  · exact holo_row_code162_index005
  · exact holo_row_code162_index006
  · exact holo_row_code162_index007
  · exact holo_row_code162_index008
  · exact holo_row_code162_index009
  · exact holo_row_code162_index010
  · exact holo_row_code162_index011
  · exact holo_row_code162_index012
  · exact holo_row_code162_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code162_index000 :
    MixedNaturalRow directData (162 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 162 0 26 (0,26) 1
  · change directData.mixedMaps[162]!.pairNumbers[0]! = 26
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,26) 0 0 2 10 162
      masks000 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[0]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index001 :
    MixedNaturalRow directData (162 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 162 1 224 (3,23) 1
  · change directData.mixedMaps[162]!.pairNumbers[1]! = 224
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,23) 0 8 2 2 162
      masks003 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[1]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index002 :
    MixedNaturalRow directData (162 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 162 2 496 (7,27) 1
  · change directData.mixedMaps[162]!.pairNumbers[2]! = 496
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,27) 4 8 6 2 162
      masks007 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[2]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index003 :
    MixedNaturalRow directData (162 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 162 3 765 (11,28) 1
  · change directData.mixedMaps[162]!.pairNumbers[3]! = 765
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,28) 4 12 6 6 162
      masks011 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[3]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index004 :
    MixedNaturalRow directData (162 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 162 4 1034 (15,29) 1
  · change directData.mixedMaps[162]!.pairNumbers[4]! = 1034
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,29) 0 12 2 6 162
      masks015 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[4]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index005 :
    MixedNaturalRow directData (162 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 162 5 2725 (40,45) 1
  · change directData.mixedMaps[162]!.pairNumbers[5]! = 2725
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,45) 1 8 3 2 162
      masks040 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[5]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index006 :
    MixedNaturalRow directData (162 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 162 6 3405 (50,55) 1
  · change directData.mixedMaps[162]!.pairNumbers[6]! = 3405
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,55) 1 9 3 3 162
      masks050 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[6]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index007 :
    MixedNaturalRow directData (162 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 162 7 4085 (60,65) 1
  · change directData.mixedMaps[162]!.pairNumbers[7]! = 4085
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,65) 0 9 2 3 162
      masks060 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[7]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index008 :
    MixedNaturalRow directData (162 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 162 8 158 (2,24) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[8]! = 158
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,24) 8 8 10 2 162
      masks002 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[8]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index009 :
    MixedNaturalRow directData (162 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 162 9 92 (1,25) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[9]! = 92
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,25) 8 0 10 10 162
      masks001 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[9]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index010 :
    MixedNaturalRow directData (162 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 162 10 1544 (23,3) 1
  · change directData.mixedMaps[162]!.pairNumbers[10]! = 1544
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,3) 2 2 0 8 162
      masks023 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[10]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index011 :
    MixedNaturalRow directData (162 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 162 11 1816 (27,7) 1
  · change directData.mixedMaps[162]!.pairNumbers[11]! = 1816
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,7) 6 2 4 8 162
      masks027 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[11]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index012 :
    MixedNaturalRow directData (162 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 162 12 1887 (28,11) 1
  · change directData.mixedMaps[162]!.pairNumbers[12]! = 1887
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,11) 6 6 4 12 162
      masks028 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[12]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index013 :
    MixedNaturalRow directData (162 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 162 13 1958 (29,15) 1
  · change directData.mixedMaps[162]!.pairNumbers[13]! = 1958
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,15) 2 6 0 12 162
      masks029 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[13]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index014 :
    MixedNaturalRow directData (162 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 162 14 3055 (45,40) 1
  · change directData.mixedMaps[162]!.pairNumbers[14]! = 3055
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,40) 3 2 1 8 162
      masks045 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[14]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index015 :
    MixedNaturalRow directData (162 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 162 15 3735 (55,50) 1
  · change directData.mixedMaps[162]!.pairNumbers[15]! = 3735
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,50) 3 3 1 9 162
      masks055 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[15]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index016 :
    MixedNaturalRow directData (162 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 162 16 4415 (65,60) 1
  · change directData.mixedMaps[162]!.pairNumbers[16]! = 4415
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,60) 2 3 0 9 162
      masks065 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[16]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index017 :
    MixedNaturalRow directData (162 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 162 17 1742 (26,0) 1
  · change directData.mixedMaps[162]!.pairNumbers[17]! = 1742
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,0) 2 10 0 0 162
      masks026 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[17]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index018 :
    MixedNaturalRow directData (162 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 162 18 1676 (25,1) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[18]! = 1676
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,1) 10 10 8 0 162
      masks025 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[18]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index019 :
    MixedNaturalRow directData (162 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 162 19 1610 (24,2) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[19]! = 1610
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,2) 10 2 8 8 162
      masks024 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[19]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index020 :
    MixedNaturalRow directData (162 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 162 20 1105 (16,33) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[20]! = 1105
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,33) 2 0 0 10 162
      masks016 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[20]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index021 :
    MixedNaturalRow directData (162 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 162 21 1303 (19,30) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[21]! = 1303
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,30) 2 8 0 2 162
      masks019 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[21]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index022 :
    MixedNaturalRow directData (162 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 162 22 1237 (18,31) 1
  · change directData.mixedMaps[162]!.pairNumbers[22]! = 1237
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,31) 10 8 8 2 162
      masks018 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[22]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index023 :
    MixedNaturalRow directData (162 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 162 23 1171 (17,32) 1
  · change directData.mixedMaps[162]!.pairNumbers[23]! = 1171
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,32) 10 0 8 10 162
      masks017 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[23]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index024 :
    MixedNaturalRow directData (162 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 162 24 2029 (30,19) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[24]! = 2029
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,19) 0 2 2 8 162
      masks030 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[24]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index025 :
    MixedNaturalRow directData (162 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 162 25 2227 (33,16) (-1)
  · change directData.mixedMaps[162]!.pairNumbers[25]! = 2227
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,16) 0 10 2 0 162
      masks033 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[25]! = (-1)
    rw [mixed_signs_code162]
    decide
  · exact Or.inr rfl

theorem mixed_row_code162_index026 :
    MixedNaturalRow directData (162 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 162 26 2161 (32,17) 1
  · change directData.mixedMaps[162]!.pairNumbers[26]! = 2161
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,17) 8 10 10 0 162
      masks032 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[26]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_row_code162_index027 :
    MixedNaturalRow directData (162 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 162 27 2095 (31,18) 1
  · change directData.mixedMaps[162]!.pairNumbers[27]! = 2095
    rw [mixed_numbers_code162]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,18) 8 2 10 8 162
      masks031 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[162]!.signs[27]! = 1
    rw [mixed_signs_code162]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code162 :
    ∀ i : Fin ((mixedCoordinates directData).gram 162).dimension,
      MixedRowSound directData (162 : Fin 256) i := by
  apply mixed_rows_of_natural directData 162 28 mixed_dimension_code162
  intro j
  fin_cases j
  · exact mixed_row_code162_index000
  · exact mixed_row_code162_index001
  · exact mixed_row_code162_index002
  · exact mixed_row_code162_index003
  · exact mixed_row_code162_index004
  · exact mixed_row_code162_index005
  · exact mixed_row_code162_index006
  · exact mixed_row_code162_index007
  · exact mixed_row_code162_index008
  · exact mixed_row_code162_index009
  · exact mixed_row_code162_index010
  · exact mixed_row_code162_index011
  · exact mixed_row_code162_index012
  · exact mixed_row_code162_index013
  · exact mixed_row_code162_index014
  · exact mixed_row_code162_index015
  · exact mixed_row_code162_index016
  · exact mixed_row_code162_index017
  · exact mixed_row_code162_index018
  · exact mixed_row_code162_index019
  · exact mixed_row_code162_index020
  · exact mixed_row_code162_index021
  · exact mixed_row_code162_index022
  · exact mixed_row_code162_index023
  · exact mixed_row_code162_index024
  · exact mixed_row_code162_index025
  · exact mixed_row_code162_index026
  · exact mixed_row_code162_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
