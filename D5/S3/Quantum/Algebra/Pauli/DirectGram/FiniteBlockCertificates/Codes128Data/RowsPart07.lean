/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart07
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart07.holo_row_code137_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code137_index000 :
    HoloNaturalRow directData (137 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 137 0 39 (sortPair 0 39) 1
  · change directData.holoMaps[137]!.pairNumbers[0]! = 39
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 39 (sortPair 0 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 39) 0 0 9 8 137
      masks000 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[0]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index001 :
    HoloNaturalRow directData (137 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 137 1 168 (sortPair 2 37) 1
  · change directData.holoMaps[137]!.pairNumbers[1]! = 168
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 168 (sortPair 2 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 37) 8 8 1 0 137
      masks002 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[1]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index002 :
    HoloNaturalRow directData (137 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 137 2 422 (sortPair 6 41) 1
  · change directData.holoMaps[137]!.pairNumbers[2]! = 422
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 422 (sortPair 6 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 41) 12 8 5 0 137
      masks006 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[2]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index003 :
    HoloNaturalRow directData (137 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 137 3 657 (sortPair 10 42) 1
  · change directData.holoMaps[137]!.pairNumbers[3]! = 657
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 657 (sortPair 10 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 42) 12 12 5 4 137
      masks010 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[3]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index004 :
    HoloNaturalRow directData (137 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 137 4 876 (sortPair 14 43) 1
  · change directData.holoMaps[137]!.pairNumbers[4]! = 876
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 876 (sortPair 14 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 43) 8 12 1 4 137
      masks014 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[4]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index005 :
    HoloNaturalRow directData (137 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 137 5 1079 (sortPair 18 44) 1
  · change directData.holoMaps[137]!.pairNumbers[5]! = 1079
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 1079 (sortPair 18 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 44) 10 8 3 0 137
      masks018 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[5]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index006 :
    HoloNaturalRow directData (137 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 137 6 1395 (sortPair 25 45) 1
  · change directData.holoMaps[137]!.pairNumbers[6]! = 1395
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 1395 (sortPair 25 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 45) 10 10 3 2 137
      masks025 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[6]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index007 :
    HoloNaturalRow directData (137 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 137 7 1662 (sortPair 32 46) 1
  · change directData.holoMaps[137]!.pairNumbers[7]! = 1662
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 1662 (sortPair 32 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 46) 8 10 1 2 137
      masks032 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[7]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index008 :
    HoloNaturalRow directData (137 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 137 8 106 (sortPair 1 40) (-1)
  · change directData.holoMaps[137]!.pairNumbers[8]! = 106
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 106 (sortPair 1 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 40) 8 0 1 8 137
      masks001 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[8]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_row_code137_index009 :
    HoloNaturalRow directData (137 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 137 9 233 (sortPair 3 38) (-1)
  · change directData.holoMaps[137]!.pairNumbers[9]! = 233
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 233 (sortPair 3 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 38) 0 8 9 0 137
      masks003 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[9]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_row_code137_index010 :
    HoloNaturalRow directData (137 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 137 10 2080 (sortPair 47 59) 1
  · change directData.holoMaps[137]!.pairNumbers[10]! = 2080
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2080 (sortPair 47 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 59) 1 1 8 9 137
      masks047 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[10]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index011 :
    HoloNaturalRow directData (137 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 137 11 2115 (sortPair 49 57) 1
  · change directData.holoMaps[137]!.pairNumbers[11]! = 2115
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2115 (sortPair 49 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 49 57) 9 9 0 1 137
      masks049 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[11]! = 1
    rw [holo_signs_code137]
    decide
  · exact Or.inl rfl

theorem holo_row_code137_index012 :
    HoloNaturalRow directData (137 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 137 12 2100 (sortPair 48 60) (-1)
  · change directData.holoMaps[137]!.pairNumbers[12]! = 2100
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2100 (sortPair 48 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 48 60) 9 1 0 9 137
      masks048 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[12]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_row_code137_index013 :
    HoloNaturalRow directData (137 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 137 13 2133 (sortPair 50 58) (-1)
  · change directData.holoMaps[137]!.pairNumbers[13]! = 2133
    rw [holo_numbers_code137]
    decide
  · exact row_decode_of_list_query directData 2133 (sortPair 50 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 58) 1 9 8 1 137
      masks050 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[137]!.signs[13]! = (-1)
    rw [holo_signs_code137]
    decide
  · exact Or.inr rfl

theorem holo_rows_code137 :
    ∀ i : Fin ((holoCoordinates directData).gram 137).dimension,
      HoloRowSound directData (137 : Fin 256) i := by
  apply holo_rows_of_natural directData 137 14 holo_dimension_code137
  intro j
  fin_cases j
  · exact holo_row_code137_index000
  · exact holo_row_code137_index001
  · exact holo_row_code137_index002
  · exact holo_row_code137_index003
  · exact holo_row_code137_index004
  · exact holo_row_code137_index005
  · exact holo_row_code137_index006
  · exact holo_row_code137_index007
  · exact holo_row_code137_index008
  · exact holo_row_code137_index009
  · exact holo_row_code137_index010
  · exact holo_row_code137_index011
  · exact holo_row_code137_index012
  · exact holo_row_code137_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code137_index000 :
    MixedNaturalRow directData (137 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 137 0 39 (0,39) 1
  · change directData.mixedMaps[137]!.pairNumbers[0]! = 39
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,39) 0 0 9 8 137
      masks000 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[0]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index001 :
    MixedNaturalRow directData (137 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 137 1 171 (2,37) 1
  · change directData.mixedMaps[137]!.pairNumbers[1]! = 171
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,37) 8 8 1 0 137
      masks002 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[1]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index002 :
    MixedNaturalRow directData (137 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 137 2 443 (6,41) 1
  · change directData.mixedMaps[137]!.pairNumbers[2]! = 443
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,41) 12 8 5 0 137
      masks006 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[2]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index003 :
    MixedNaturalRow directData (137 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 137 3 712 (10,42) 1
  · change directData.mixedMaps[137]!.pairNumbers[3]! = 712
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,42) 12 12 5 4 137
      masks010 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[3]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index004 :
    MixedNaturalRow directData (137 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 137 4 981 (14,43) 1
  · change directData.mixedMaps[137]!.pairNumbers[4]! = 981
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,43) 8 12 1 4 137
      masks014 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[4]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index005 :
    MixedNaturalRow directData (137 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 137 5 1250 (18,44) 1
  · change directData.mixedMaps[137]!.pairNumbers[5]! = 1250
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,44) 10 8 3 0 137
      masks018 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[5]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index006 :
    MixedNaturalRow directData (137 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 137 6 1720 (25,45) 1
  · change directData.mixedMaps[137]!.pairNumbers[6]! = 1720
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,45) 10 10 3 2 137
      masks025 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[6]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index007 :
    MixedNaturalRow directData (137 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 137 7 2190 (32,46) 1
  · change directData.mixedMaps[137]!.pairNumbers[7]! = 2190
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,46) 8 10 1 2 137
      masks032 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[7]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index008 :
    MixedNaturalRow directData (137 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 137 8 107 (1,40) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[8]! = 107
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,40) 8 0 1 8 137
      masks001 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[8]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index009 :
    MixedNaturalRow directData (137 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 137 9 239 (3,38) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[9]! = 239
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,38) 0 8 9 0 137
      masks003 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[9]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index010 :
    MixedNaturalRow directData (137 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 137 10 2481 (37,2) 1
  · change directData.mixedMaps[137]!.pairNumbers[10]! = 2481
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,2) 1 0 8 8 137
      masks037 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[10]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index011 :
    MixedNaturalRow directData (137 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 137 11 2753 (41,6) 1
  · change directData.mixedMaps[137]!.pairNumbers[11]! = 2753
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,6) 5 0 12 8 137
      masks041 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[11]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index012 :
    MixedNaturalRow directData (137 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 137 12 2824 (42,10) 1
  · change directData.mixedMaps[137]!.pairNumbers[12]! = 2824
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,10) 5 4 12 12 137
      masks042 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[12]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index013 :
    MixedNaturalRow directData (137 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 137 13 2895 (43,14) 1
  · change directData.mixedMaps[137]!.pairNumbers[13]! = 2895
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,14) 1 4 8 12 137
      masks043 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[13]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index014 :
    MixedNaturalRow directData (137 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 137 14 2966 (44,18) 1
  · change directData.mixedMaps[137]!.pairNumbers[14]! = 2966
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,18) 3 0 10 8 137
      masks044 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[14]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index015 :
    MixedNaturalRow directData (137 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 137 15 3040 (45,25) 1
  · change directData.mixedMaps[137]!.pairNumbers[15]! = 3040
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,25) 3 2 10 10 137
      masks045 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[15]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index016 :
    MixedNaturalRow directData (137 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 137 16 3114 (46,32) 1
  · change directData.mixedMaps[137]!.pairNumbers[16]! = 3114
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,32) 1 2 8 10 137
      masks046 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[16]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index017 :
    MixedNaturalRow directData (137 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 137 17 2613 (39,0) 1
  · change directData.mixedMaps[137]!.pairNumbers[17]! = 2613
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,0) 9 8 0 0 137
      masks039 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[17]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index018 :
    MixedNaturalRow directData (137 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 137 18 2549 (38,3) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[18]! = 2549
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,3) 9 0 0 8 137
      masks038 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[18]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index019 :
    MixedNaturalRow directData (137 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 137 19 2681 (40,1) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[19]! = 2681
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,1) 1 8 8 0 137
      masks040 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[19]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index020 :
    MixedNaturalRow directData (137 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 137 20 3208 (47,59) 1
  · change directData.mixedMaps[137]!.pairNumbers[20]! = 3208
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,59) 1 1 8 9 137
      masks047 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[20]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index021 :
    MixedNaturalRow directData (137 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 137 21 3340 (49,57) 1
  · change directData.mixedMaps[137]!.pairNumbers[21]! = 3340
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,57) 9 9 0 1 137
      masks049 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[21]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index022 :
    MixedNaturalRow directData (137 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 137 22 3276 (48,60) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[22]! = 3276
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,60) 9 1 0 9 137
      masks048 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[22]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index023 :
    MixedNaturalRow directData (137 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 137 23 3408 (50,58) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[23]! = 3408
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,58) 1 9 8 1 137
      masks050 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[23]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index024 :
    MixedNaturalRow directData (137 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 137 24 3868 (57,49) 1
  · change directData.mixedMaps[137]!.pairNumbers[24]! = 3868
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,49) 0 1 9 9 137
      masks057 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[24]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index025 :
    MixedNaturalRow directData (137 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 137 25 4000 (59,47) 1
  · change directData.mixedMaps[137]!.pairNumbers[25]! = 4000
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,47) 8 9 1 1 137
      masks059 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[25]! = 1
    rw [mixed_signs_code137]
    decide
  · exact Or.inl rfl

theorem mixed_row_code137_index026 :
    MixedNaturalRow directData (137 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 137 26 3936 (58,50) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[26]! = 3936
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,50) 8 1 1 9 137
      masks058 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[26]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_row_code137_index027 :
    MixedNaturalRow directData (137 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 137 27 4068 (60,48) (-1)
  · change directData.mixedMaps[137]!.pairNumbers[27]! = 4068
    rw [mixed_numbers_code137]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,48) 0 9 9 1 137
      masks060 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[137]!.signs[27]! = (-1)
    rw [mixed_signs_code137]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code137 :
    ∀ i : Fin ((mixedCoordinates directData).gram 137).dimension,
      MixedRowSound directData (137 : Fin 256) i := by
  apply mixed_rows_of_natural directData 137 28 mixed_dimension_code137
  intro j
  fin_cases j
  · exact mixed_row_code137_index000
  · exact mixed_row_code137_index001
  · exact mixed_row_code137_index002
  · exact mixed_row_code137_index003
  · exact mixed_row_code137_index004
  · exact mixed_row_code137_index005
  · exact mixed_row_code137_index006
  · exact mixed_row_code137_index007
  · exact mixed_row_code137_index008
  · exact mixed_row_code137_index009
  · exact mixed_row_code137_index010
  · exact mixed_row_code137_index011
  · exact mixed_row_code137_index012
  · exact mixed_row_code137_index013
  · exact mixed_row_code137_index014
  · exact mixed_row_code137_index015
  · exact mixed_row_code137_index016
  · exact mixed_row_code137_index017
  · exact mixed_row_code137_index018
  · exact mixed_row_code137_index019
  · exact mixed_row_code137_index020
  · exact mixed_row_code137_index021
  · exact mixed_row_code137_index022
  · exact mixed_row_code137_index023
  · exact mixed_row_code137_index024
  · exact mixed_row_code137_index025
  · exact mixed_row_code137_index026
  · exact mixed_row_code137_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
