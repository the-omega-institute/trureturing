/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart00.holo_row_code129_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code129_index000 :
    HoloNaturalRow directData (129 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 129 0 40 (sortPair 0 40) 1
  · change directData.holoMaps[129]!.pairNumbers[0]! = 40
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 40 (sortPair 0 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 40) 0 0 1 8 129
      masks000 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[0]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index001 :
    HoloNaturalRow directData (129 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 129 1 232 (sortPair 3 37) 1
  · change directData.holoMaps[129]!.pairNumbers[1]! = 232
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 232 (sortPair 3 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 37) 0 8 1 0 129
      masks003 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[1]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index002 :
    HoloNaturalRow directData (129 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 129 2 482 (sortPair 7 41) 1
  · change directData.holoMaps[129]!.pairNumbers[2]! = 482
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 482 (sortPair 7 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 41) 4 8 5 0 129
      masks007 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[2]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index003 :
    HoloNaturalRow directData (129 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 129 3 713 (sortPair 11 42) 1
  · change directData.holoMaps[129]!.pairNumbers[3]! = 713
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 713 (sortPair 11 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 42) 4 12 5 4 129
      masks011 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[3]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index004 :
    HoloNaturalRow directData (129 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 129 4 928 (sortPair 15 43) 1
  · change directData.holoMaps[129]!.pairNumbers[4]! = 928
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 928 (sortPair 15 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 43) 0 12 1 4 129
      masks015 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[4]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index005 :
    HoloNaturalRow directData (129 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 129 5 1127 (sortPair 19 44) 1
  · change directData.holoMaps[129]!.pairNumbers[5]! = 1127
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 1127 (sortPair 19 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 44) 2 8 3 0 129
      masks019 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[5]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index006 :
    HoloNaturalRow directData (129 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 129 6 1436 (sortPair 26 45) 1
  · change directData.holoMaps[129]!.pairNumbers[6]! = 1436
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 1436 (sortPair 26 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 45) 2 10 3 2 129
      masks026 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[6]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index007 :
    HoloNaturalRow directData (129 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 129 7 1696 (sortPair 33 46) 1
  · change directData.holoMaps[129]!.pairNumbers[7]! = 1696
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 1696 (sortPair 33 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 46) 0 10 1 2 129
      masks033 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[7]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index008 :
    HoloNaturalRow directData (129 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 129 8 169 (sortPair 2 38) (-1)
  · change directData.holoMaps[129]!.pairNumbers[8]! = 169
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 169 (sortPair 2 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 38) 8 8 9 0 129
      masks002 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[8]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_row_code129_index009 :
    HoloNaturalRow directData (129 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 129 9 105 (sortPair 1 39) (-1)
  · change directData.holoMaps[129]!.pairNumbers[9]! = 105
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 105 (sortPair 1 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 39) 8 0 9 8 129
      masks001 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[9]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_row_code129_index010 :
    HoloNaturalRow directData (129 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 129 10 2081 (sortPair 47 60) 1
  · change directData.holoMaps[129]!.pairNumbers[10]! = 2081
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2081 (sortPair 47 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 60) 1 1 0 9 129
      masks047 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[10]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index011 :
    HoloNaturalRow directData (129 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 129 11 2132 (sortPair 50 57) 1
  · change directData.holoMaps[129]!.pairNumbers[11]! = 2132
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2132 (sortPair 50 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 57) 1 9 0 1 129
      masks050 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[11]! = 1
    rw [holo_signs_code129]
    decide
  · exact Or.inl rfl

theorem holo_row_code129_index012 :
    HoloNaturalRow directData (129 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 129 12 2116 (sortPair 49 58) (-1)
  · change directData.holoMaps[129]!.pairNumbers[12]! = 2116
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2116 (sortPair 49 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 58) 9 9 8 1 129
      masks049 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[12]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_row_code129_index013 :
    HoloNaturalRow directData (129 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 129 13 2099 (sortPair 48 59) (-1)
  · change directData.holoMaps[129]!.pairNumbers[13]! = 2099
    rw [holo_numbers_code129]
    decide
  · exact row_decode_of_list_query directData 2099 (sortPair 48 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 59) 9 1 8 9 129
      masks048 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[129]!.signs[13]! = (-1)
    rw [holo_signs_code129]
    decide
  · exact Or.inr rfl

theorem holo_rows_code129 :
    ∀ i : Fin ((holoCoordinates directData).gram 129).dimension,
      HoloRowSound directData (129 : Fin 256) i := by
  apply holo_rows_of_natural directData 129 14 holo_dimension_code129
  intro j
  fin_cases j
  · exact holo_row_code129_index000
  · exact holo_row_code129_index001
  · exact holo_row_code129_index002
  · exact holo_row_code129_index003
  · exact holo_row_code129_index004
  · exact holo_row_code129_index005
  · exact holo_row_code129_index006
  · exact holo_row_code129_index007
  · exact holo_row_code129_index008
  · exact holo_row_code129_index009
  · exact holo_row_code129_index010
  · exact holo_row_code129_index011
  · exact holo_row_code129_index012
  · exact holo_row_code129_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code129_index000 :
    MixedNaturalRow directData (129 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 129 0 40 (0,40) 1
  · change directData.mixedMaps[129]!.pairNumbers[0]! = 40
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,40) 0 0 1 8 129
      masks000 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[0]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index001 :
    MixedNaturalRow directData (129 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 129 1 238 (3,37) 1
  · change directData.mixedMaps[129]!.pairNumbers[1]! = 238
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,37) 0 8 1 0 129
      masks003 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[1]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index002 :
    MixedNaturalRow directData (129 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 129 2 510 (7,41) 1
  · change directData.mixedMaps[129]!.pairNumbers[2]! = 510
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,41) 4 8 5 0 129
      masks007 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[2]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index003 :
    MixedNaturalRow directData (129 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 129 3 779 (11,42) 1
  · change directData.mixedMaps[129]!.pairNumbers[3]! = 779
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,42) 4 12 5 4 129
      masks011 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[3]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index004 :
    MixedNaturalRow directData (129 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 129 4 1048 (15,43) 1
  · change directData.mixedMaps[129]!.pairNumbers[4]! = 1048
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,43) 0 12 1 4 129
      masks015 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[4]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index005 :
    MixedNaturalRow directData (129 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 129 5 1317 (19,44) 1
  · change directData.mixedMaps[129]!.pairNumbers[5]! = 1317
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,44) 2 8 3 0 129
      masks019 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[5]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index006 :
    MixedNaturalRow directData (129 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 129 6 1787 (26,45) 1
  · change directData.mixedMaps[129]!.pairNumbers[6]! = 1787
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,45) 2 10 3 2 129
      masks026 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[6]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index007 :
    MixedNaturalRow directData (129 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 129 7 2257 (33,46) 1
  · change directData.mixedMaps[129]!.pairNumbers[7]! = 2257
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,46) 0 10 1 2 129
      masks033 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[7]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index008 :
    MixedNaturalRow directData (129 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 129 8 172 (2,38) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[8]! = 172
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,38) 8 8 9 0 129
      masks002 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[8]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index009 :
    MixedNaturalRow directData (129 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 129 9 106 (1,39) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[9]! = 106
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,39) 8 0 9 8 129
      masks001 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[9]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index010 :
    MixedNaturalRow directData (129 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 129 10 2482 (37,3) 1
  · change directData.mixedMaps[129]!.pairNumbers[10]! = 2482
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,3) 1 0 0 8 129
      masks037 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[10]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index011 :
    MixedNaturalRow directData (129 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 129 11 2754 (41,7) 1
  · change directData.mixedMaps[129]!.pairNumbers[11]! = 2754
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,7) 5 0 4 8 129
      masks041 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[11]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index012 :
    MixedNaturalRow directData (129 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 129 12 2825 (42,11) 1
  · change directData.mixedMaps[129]!.pairNumbers[12]! = 2825
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,11) 5 4 4 12 129
      masks042 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[12]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index013 :
    MixedNaturalRow directData (129 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 129 13 2896 (43,15) 1
  · change directData.mixedMaps[129]!.pairNumbers[13]! = 2896
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,15) 1 4 0 12 129
      masks043 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[13]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index014 :
    MixedNaturalRow directData (129 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 129 14 2967 (44,19) 1
  · change directData.mixedMaps[129]!.pairNumbers[14]! = 2967
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,19) 3 0 2 8 129
      masks044 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[14]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index015 :
    MixedNaturalRow directData (129 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 129 15 3041 (45,26) 1
  · change directData.mixedMaps[129]!.pairNumbers[15]! = 3041
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,26) 3 2 2 10 129
      masks045 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[15]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index016 :
    MixedNaturalRow directData (129 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 129 16 3115 (46,33) 1
  · change directData.mixedMaps[129]!.pairNumbers[16]! = 3115
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,33) 1 2 0 10 129
      masks046 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[16]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index017 :
    MixedNaturalRow directData (129 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 129 17 2680 (40,0) 1
  · change directData.mixedMaps[129]!.pairNumbers[17]! = 2680
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,0) 1 8 0 0 129
      masks040 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[17]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index018 :
    MixedNaturalRow directData (129 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 129 18 2614 (39,1) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[18]! = 2614
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,1) 9 8 8 0 129
      masks039 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[18]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index019 :
    MixedNaturalRow directData (129 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 129 19 2548 (38,2) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[19]! = 2548
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,2) 9 0 8 8 129
      masks038 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[19]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index020 :
    MixedNaturalRow directData (129 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 129 20 3209 (47,60) 1
  · change directData.mixedMaps[129]!.pairNumbers[20]! = 3209
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,60) 1 1 0 9 129
      masks047 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[20]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index021 :
    MixedNaturalRow directData (129 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 129 21 3407 (50,57) 1
  · change directData.mixedMaps[129]!.pairNumbers[21]! = 3407
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,57) 1 9 0 1 129
      masks050 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[21]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index022 :
    MixedNaturalRow directData (129 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 129 22 3341 (49,58) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[22]! = 3341
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,58) 9 9 8 1 129
      masks049 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[22]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index023 :
    MixedNaturalRow directData (129 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 129 23 3275 (48,59) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[23]! = 3275
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,59) 9 1 8 9 129
      masks048 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[23]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index024 :
    MixedNaturalRow directData (129 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 129 24 3869 (57,50) 1
  · change directData.mixedMaps[129]!.pairNumbers[24]! = 3869
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,50) 0 1 1 9 129
      masks057 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[24]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index025 :
    MixedNaturalRow directData (129 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 129 25 4067 (60,47) 1
  · change directData.mixedMaps[129]!.pairNumbers[25]! = 4067
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,47) 0 9 1 1 129
      masks060 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[25]! = 1
    rw [mixed_signs_code129]
    decide
  · exact Or.inl rfl

theorem mixed_row_code129_index026 :
    MixedNaturalRow directData (129 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 129 26 4001 (59,48) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[26]! = 4001
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,48) 8 9 9 1 129
      masks059 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[26]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_row_code129_index027 :
    MixedNaturalRow directData (129 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 129 27 3935 (58,49) (-1)
  · change directData.mixedMaps[129]!.pairNumbers[27]! = 3935
    rw [mixed_numbers_code129]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,49) 8 1 9 9 129
      masks058 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[129]!.signs[27]! = (-1)
    rw [mixed_signs_code129]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code129 :
    ∀ i : Fin ((mixedCoordinates directData).gram 129).dimension,
      MixedRowSound directData (129 : Fin 256) i := by
  apply mixed_rows_of_natural directData 129 28 mixed_dimension_code129
  intro j
  fin_cases j
  · exact mixed_row_code129_index000
  · exact mixed_row_code129_index001
  · exact mixed_row_code129_index002
  · exact mixed_row_code129_index003
  · exact mixed_row_code129_index004
  · exact mixed_row_code129_index005
  · exact mixed_row_code129_index006
  · exact mixed_row_code129_index007
  · exact mixed_row_code129_index008
  · exact mixed_row_code129_index009
  · exact mixed_row_code129_index010
  · exact mixed_row_code129_index011
  · exact mixed_row_code129_index012
  · exact mixed_row_code129_index013
  · exact mixed_row_code129_index014
  · exact mixed_row_code129_index015
  · exact mixed_row_code129_index016
  · exact mixed_row_code129_index017
  · exact mixed_row_code129_index018
  · exact mixed_row_code129_index019
  · exact mixed_row_code129_index020
  · exact mixed_row_code129_index021
  · exact mixed_row_code129_index022
  · exact mixed_row_code129_index023
  · exact mixed_row_code129_index024
  · exact mixed_row_code129_index025
  · exact mixed_row_code129_index026
  · exact mixed_row_code129_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
