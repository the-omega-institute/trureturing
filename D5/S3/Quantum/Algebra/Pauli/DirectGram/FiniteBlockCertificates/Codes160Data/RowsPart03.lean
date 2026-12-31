/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart03.holo_row_code163_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code163_index000 :
    HoloNaturalRow directData (163 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 163 0 240 (sortPair 3 45) 1
  · change directData.holoMaps[163]!.pairNumbers[0]! = 240
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 240 (sortPair 3 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 45) 0 8 3 2 163
      masks003 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[0]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index001 :
    HoloNaturalRow directData (163 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 163 1 1305 (sortPair 23 40) 1
  · change directData.holoMaps[163]!.pairNumbers[1]! = 1305
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1305 (sortPair 23 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 40) 2 2 1 8 163
      masks023 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[1]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index002 :
    HoloNaturalRow directData (163 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 163 2 1428 (sortPair 26 37) 1
  · change directData.holoMaps[163]!.pairNumbers[2]! = 1428
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1428 (sortPair 26 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 37) 2 10 1 0 163
      masks026 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[2]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index003 :
    HoloNaturalRow directData (163 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 163 3 1388 (sortPair 25 38) (-1)
  · change directData.holoMaps[163]!.pairNumbers[3]! = 1388
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1388 (sortPair 25 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 38) 10 10 9 0 163
      masks025 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[3]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index004 :
    HoloNaturalRow directData (163 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 163 4 1347 (sortPair 24 39) (-1)
  · change directData.holoMaps[163]!.pairNumbers[4]! = 1347
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1347 (sortPair 24 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 39) 10 2 9 8 163
      masks024 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[4]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index005 :
    HoloNaturalRow directData (163 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 163 5 1129 (sortPair 19 46) (-1)
  · change directData.holoMaps[163]!.pairNumbers[5]! = 1129
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1129 (sortPair 19 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 46) 2 8 1 2 163
      masks019 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[5]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index006 :
    HoloNaturalRow directData (163 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 163 6 1694 (sortPair 33 44) (-1)
  · change directData.holoMaps[163]!.pairNumbers[6]! = 1694
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 1694 (sortPair 33 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 44) 0 10 3 0 163
      masks033 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[6]! = (-1)
    rw [holo_signs_code163]
    decide
  · exact Or.inr rfl

theorem holo_row_code163_index007 :
    HoloNaturalRow directData (163 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 163 7 2140 (sortPair 50 65) 1
  · change directData.holoMaps[163]!.pairNumbers[7]! = 2140
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 2140 (sortPair 50 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 65) 1 9 2 3 163
      masks050 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[7]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_row_code163_index008 :
    HoloNaturalRow directData (163 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 163 8 2205 (sortPair 55 60) 1
  · change directData.holoMaps[163]!.pairNumbers[8]! = 2205
    rw [holo_numbers_code163]
    decide
  · exact row_decode_of_list_query directData 2205 (sortPair 55 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 60) 3 3 0 9 163
      masks055 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[163]!.signs[8]! = 1
    rw [holo_signs_code163]
    decide
  · exact Or.inl rfl

theorem holo_rows_code163 :
    ∀ i : Fin ((holoCoordinates directData).gram 163).dimension,
      HoloRowSound directData (163 : Fin 256) i := by
  apply holo_rows_of_natural directData 163 9 holo_dimension_code163
  intro j
  fin_cases j
  · exact holo_row_code163_index000
  · exact holo_row_code163_index001
  · exact holo_row_code163_index002
  · exact holo_row_code163_index003
  · exact holo_row_code163_index004
  · exact holo_row_code163_index005
  · exact holo_row_code163_index006
  · exact holo_row_code163_index007
  · exact holo_row_code163_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code163_index000 :
    MixedNaturalRow directData (163 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 163 0 246 (3,45) 1
  · change directData.mixedMaps[163]!.pairNumbers[0]! = 246
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,45) 0 8 3 2 163
      masks003 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[0]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index001 :
    MixedNaturalRow directData (163 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 163 1 1581 (23,40) 1
  · change directData.mixedMaps[163]!.pairNumbers[1]! = 1581
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,40) 2 2 1 8 163
      masks023 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[1]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index002 :
    MixedNaturalRow directData (163 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 163 2 1779 (26,37) 1
  · change directData.mixedMaps[163]!.pairNumbers[2]! = 1779
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,37) 2 10 1 0 163
      masks026 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[2]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index003 :
    MixedNaturalRow directData (163 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 163 3 1713 (25,38) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[3]! = 1713
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,38) 10 10 9 0 163
      masks025 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[3]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index004 :
    MixedNaturalRow directData (163 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 163 4 1647 (24,39) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[4]! = 1647
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,39) 10 2 9 8 163
      masks024 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[4]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index005 :
    MixedNaturalRow directData (163 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 163 5 1319 (19,46) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[5]! = 1319
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,46) 2 8 1 2 163
      masks019 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[5]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index006 :
    MixedNaturalRow directData (163 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 163 6 2255 (33,44) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[6]! = 2255
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,44) 0 10 3 0 163
      masks033 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[6]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index007 :
    MixedNaturalRow directData (163 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 163 7 2505 (37,26) 1
  · change directData.mixedMaps[163]!.pairNumbers[7]! = 2505
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,26) 1 0 2 10 163
      masks037 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[7]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index008 :
    MixedNaturalRow directData (163 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 163 8 2703 (40,23) 1
  · change directData.mixedMaps[163]!.pairNumbers[8]! = 2703
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,23) 1 8 2 2 163
      masks040 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[8]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index009 :
    MixedNaturalRow directData (163 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 163 9 2637 (39,24) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[9]! = 2637
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,24) 9 8 10 2 163
      masks039 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[9]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index010 :
    MixedNaturalRow directData (163 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 163 10 2571 (38,25) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[10]! = 2571
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,25) 9 0 10 10 163
      masks038 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[10]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index011 :
    MixedNaturalRow directData (163 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 163 11 3018 (45,3) 1
  · change directData.mixedMaps[163]!.pairNumbers[11]! = 3018
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,3) 3 2 0 8 163
      masks045 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[11]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index012 :
    MixedNaturalRow directData (163 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 163 12 2981 (44,33) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[12]! = 2981
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,33) 3 0 0 10 163
      masks044 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[12]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index013 :
    MixedNaturalRow directData (163 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 163 13 3101 (46,19) (-1)
  · change directData.mixedMaps[163]!.pairNumbers[13]! = 3101
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,19) 1 2 2 8 163
      masks046 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[13]! = (-1)
    rw [mixed_signs_code163]
    decide
  · exact Or.inr rfl

theorem mixed_row_code163_index014 :
    MixedNaturalRow directData (163 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 163 14 3415 (50,65) 1
  · change directData.mixedMaps[163]!.pairNumbers[14]! = 3415
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,65) 1 9 2 3 163
      masks050 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[14]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index015 :
    MixedNaturalRow directData (163 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 163 15 3745 (55,60) 1
  · change directData.mixedMaps[163]!.pairNumbers[15]! = 3745
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,60) 3 3 0 9 163
      masks055 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[15]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index016 :
    MixedNaturalRow directData (163 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 163 16 4075 (60,55) 1
  · change directData.mixedMaps[163]!.pairNumbers[16]! = 4075
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,55) 0 9 3 3 163
      masks060 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[16]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_row_code163_index017 :
    MixedNaturalRow directData (163 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 163 17 4405 (65,50) 1
  · change directData.mixedMaps[163]!.pairNumbers[17]! = 4405
    rw [mixed_numbers_code163]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,50) 2 3 1 9 163
      masks065 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[163]!.signs[17]! = 1
    rw [mixed_signs_code163]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code163 :
    ∀ i : Fin ((mixedCoordinates directData).gram 163).dimension,
      MixedRowSound directData (163 : Fin 256) i := by
  apply mixed_rows_of_natural directData 163 18 mixed_dimension_code163
  intro j
  fin_cases j
  · exact mixed_row_code163_index000
  · exact mixed_row_code163_index001
  · exact mixed_row_code163_index002
  · exact mixed_row_code163_index003
  · exact mixed_row_code163_index004
  · exact mixed_row_code163_index005
  · exact mixed_row_code163_index006
  · exact mixed_row_code163_index007
  · exact mixed_row_code163_index008
  · exact mixed_row_code163_index009
  · exact mixed_row_code163_index010
  · exact mixed_row_code163_index011
  · exact mixed_row_code163_index012
  · exact mixed_row_code163_index013
  · exact mixed_row_code163_index014
  · exact mixed_row_code163_index015
  · exact mixed_row_code163_index016
  · exact mixed_row_code163_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
