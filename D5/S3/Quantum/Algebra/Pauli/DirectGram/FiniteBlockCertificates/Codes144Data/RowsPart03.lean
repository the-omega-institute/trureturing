/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/RowsPart03.holo_row_code147_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes144Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code147_index000 :
    HoloNaturalRow directData (147 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 147 0 249 (sortPair 3 54) 1
  · change directData.holoMaps[147]!.pairNumbers[0]! = 249
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 249 (sortPair 3 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 54) 0 8 3 1 147
      masks003 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[0]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index001 :
    HoloNaturalRow directData (147 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 147 1 986 (sortPair 16 50) 1
  · change directData.holoMaps[147]!.pairNumbers[1]! = 986
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 986 (sortPair 16 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 50) 2 0 1 9 147
      masks016 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[1]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index002 :
    HoloNaturalRow directData (147 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 147 2 1130 (sortPair 19 47) 1
  · change directData.holoMaps[147]!.pairNumbers[2]! = 1130
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1130 (sortPair 19 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 47) 2 8 1 1 147
      masks019 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[2]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index003 :
    HoloNaturalRow directData (147 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 147 3 1083 (sortPair 18 48) (-1)
  · change directData.holoMaps[147]!.pairNumbers[3]! = 1083
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1083 (sortPair 18 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 48) 10 8 9 1 147
      masks018 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[3]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_row_code147_index004 :
    HoloNaturalRow directData (147 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 147 4 1035 (sortPair 17 49) (-1)
  · change directData.holoMaps[147]!.pairNumbers[4]! = 1035
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1035 (sortPair 17 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 49) 10 0 9 9 147
      masks017 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[4]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_row_code147_index005 :
    HoloNaturalRow directData (147 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 147 5 1447 (sortPair 26 56) 1
  · change directData.holoMaps[147]!.pairNumbers[5]! = 1447
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1447 (sortPair 26 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 56) 2 10 1 3 147
      masks026 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[5]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index006 :
    HoloNaturalRow directData (147 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 147 6 1705 (sortPair 33 55) 1
  · change directData.holoMaps[147]!.pairNumbers[6]! = 1705
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1705 (sortPair 33 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 55) 0 10 3 3 147
      masks033 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[6]! = 1
    rw [holo_signs_code147]
    decide
  · exact Or.inl rfl

theorem holo_row_code147_index007 :
    HoloNaturalRow directData (147 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 147 7 1924 (sortPair 40 64) (-1)
  · change directData.holoMaps[147]!.pairNumbers[7]! = 1924
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 1924 (sortPair 40 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 64) 1 8 2 1 147
      masks040 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[7]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_row_code147_index008 :
    HoloNaturalRow directData (147 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 147 8 2018 (sortPair 44 60) (-1)
  · change directData.holoMaps[147]!.pairNumbers[8]! = 2018
    rw [holo_numbers_code147]
    decide
  · exact row_decode_of_list_query directData 2018 (sortPair 44 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 60) 3 0 0 9 147
      masks044 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[147]!.signs[8]! = (-1)
    rw [holo_signs_code147]
    decide
  · exact Or.inr rfl

theorem holo_rows_code147 :
    ∀ i : Fin ((holoCoordinates directData).gram 147).dimension,
      HoloRowSound directData (147 : Fin 256) i := by
  apply holo_rows_of_natural directData 147 9 holo_dimension_code147
  intro j
  fin_cases j
  · exact holo_row_code147_index000
  · exact holo_row_code147_index001
  · exact holo_row_code147_index002
  · exact holo_row_code147_index003
  · exact holo_row_code147_index004
  · exact holo_row_code147_index005
  · exact holo_row_code147_index006
  · exact holo_row_code147_index007
  · exact holo_row_code147_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code147_index000 :
    MixedNaturalRow directData (147 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 147 0 255 (3,54) 1
  · change directData.mixedMaps[147]!.pairNumbers[0]! = 255
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,54) 0 8 3 1 147
      masks003 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[0]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index001 :
    MixedNaturalRow directData (147 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 147 1 1122 (16,50) 1
  · change directData.mixedMaps[147]!.pairNumbers[1]! = 1122
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,50) 2 0 1 9 147
      masks016 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[1]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index002 :
    MixedNaturalRow directData (147 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 147 2 1320 (19,47) 1
  · change directData.mixedMaps[147]!.pairNumbers[2]! = 1320
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,47) 2 8 1 1 147
      masks019 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[2]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index003 :
    MixedNaturalRow directData (147 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 147 3 1254 (18,48) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[3]! = 1254
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,48) 10 8 9 1 147
      masks018 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[3]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index004 :
    MixedNaturalRow directData (147 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 147 4 1188 (17,49) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[4]! = 1188
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,49) 10 0 9 9 147
      masks017 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[4]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index005 :
    MixedNaturalRow directData (147 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 147 5 1798 (26,56) 1
  · change directData.mixedMaps[147]!.pairNumbers[5]! = 1798
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,56) 2 10 1 3 147
      masks026 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[5]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index006 :
    MixedNaturalRow directData (147 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 147 6 2266 (33,55) 1
  · change directData.mixedMaps[147]!.pairNumbers[6]! = 2266
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,55) 0 10 3 3 147
      masks033 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[6]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index007 :
    MixedNaturalRow directData (147 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 147 7 3168 (47,19) 1
  · change directData.mixedMaps[147]!.pairNumbers[7]! = 3168
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,19) 1 1 2 8 147
      masks047 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[7]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index008 :
    MixedNaturalRow directData (147 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 147 8 3366 (50,16) 1
  · change directData.mixedMaps[147]!.pairNumbers[8]! = 3366
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,16) 1 9 2 0 147
      masks050 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[8]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index009 :
    MixedNaturalRow directData (147 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 147 9 3300 (49,17) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[9]! = 3300
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,17) 9 9 10 0 147
      masks049 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[9]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index010 :
    MixedNaturalRow directData (147 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 147 10 3234 (48,18) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[10]! = 3234
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,18) 9 1 10 8 147
      masks048 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[10]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index011 :
    MixedNaturalRow directData (147 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 147 11 3621 (54,3) 1
  · change directData.mixedMaps[147]!.pairNumbers[11]! = 3621
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,3) 3 1 0 8 147
      masks054 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[11]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index012 :
    MixedNaturalRow directData (147 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 147 12 3718 (55,33) 1
  · change directData.mixedMaps[147]!.pairNumbers[12]! = 3718
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,33) 3 3 0 10 147
      masks055 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[12]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index013 :
    MixedNaturalRow directData (147 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 147 13 3778 (56,26) 1
  · change directData.mixedMaps[147]!.pairNumbers[13]! = 3778
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,26) 1 3 2 10 147
      masks056 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[13]! = 1
    rw [mixed_signs_code147]
    decide
  · exact Or.inl rfl

theorem mixed_row_code147_index014 :
    MixedNaturalRow directData (147 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 147 14 2744 (40,64) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[14]! = 2744
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,64) 1 8 2 1 147
      masks040 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[14]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index015 :
    MixedNaturalRow directData (147 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 147 15 3008 (44,60) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[15]! = 3008
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,60) 3 0 0 9 147
      masks044 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[15]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index016 :
    MixedNaturalRow directData (147 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 147 16 4064 (60,44) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[16]! = 4064
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,44) 0 9 3 0 147
      masks060 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[16]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_row_code147_index017 :
    MixedNaturalRow directData (147 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 147 17 4328 (64,40) (-1)
  · change directData.mixedMaps[147]!.pairNumbers[17]! = 4328
    rw [mixed_numbers_code147]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,40) 2 1 1 8 147
      masks064 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[147]!.signs[17]! = (-1)
    rw [mixed_signs_code147]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code147 :
    ∀ i : Fin ((mixedCoordinates directData).gram 147).dimension,
      MixedRowSound directData (147 : Fin 256) i := by
  apply mixed_rows_of_natural directData 147 18 mixed_dimension_code147
  intro j
  fin_cases j
  · exact mixed_row_code147_index000
  · exact mixed_row_code147_index001
  · exact mixed_row_code147_index002
  · exact mixed_row_code147_index003
  · exact mixed_row_code147_index004
  · exact mixed_row_code147_index005
  · exact mixed_row_code147_index006
  · exact mixed_row_code147_index007
  · exact mixed_row_code147_index008
  · exact mixed_row_code147_index009
  · exact mixed_row_code147_index010
  · exact mixed_row_code147_index011
  · exact mixed_row_code147_index012
  · exact mixed_row_code147_index013
  · exact mixed_row_code147_index014
  · exact mixed_row_code147_index015
  · exact mixed_row_code147_index016
  · exact mixed_row_code147_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
