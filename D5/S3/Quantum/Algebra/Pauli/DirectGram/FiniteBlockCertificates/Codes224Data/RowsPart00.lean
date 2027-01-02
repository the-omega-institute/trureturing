/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart00.holo_row_code224_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code224_index000 :
    HoloNaturalRow directData (224 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 224 0 231 (sortPair 3 36) 1
  · change directData.holoMaps[224]!.pairNumbers[0]! = 231
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 231 (sortPair 3 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 36) 0 8 0 6 224
      masks003 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[0]! = 1
    rw [holo_signs_code224]
    decide
  · exact Or.inl rfl

theorem holo_row_code224_index001 :
    HoloNaturalRow directData (224 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 224 1 759 (sortPair 12 33) 1
  · change directData.holoMaps[224]!.pairNumbers[1]! = 759
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 759 (sortPair 12 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 33) 0 4 0 10 224
      masks012 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[1]! = 1
    rw [holo_signs_code224]
    decide
  · exact Or.inl rfl

theorem holo_row_code224_index002 :
    HoloNaturalRow directData (224 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 224 2 915 (sortPair 15 30) 1
  · change directData.holoMaps[224]!.pairNumbers[2]! = 915
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 915 (sortPair 15 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 30) 0 12 0 2 224
      masks015 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[2]! = 1
    rw [holo_signs_code224]
    decide
  · exact Or.inl rfl

theorem holo_row_code224_index003 :
    HoloNaturalRow directData (224 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 224 3 864 (sortPair 14 31) (-1)
  · change directData.holoMaps[224]!.pairNumbers[3]! = 864
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 864 (sortPair 14 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 31) 8 12 8 2 224
      masks014 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[3]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index004 :
    HoloNaturalRow directData (224 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 224 4 812 (sortPair 13 32) (-1)
  · change directData.holoMaps[224]!.pairNumbers[4]! = 812
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 812 (sortPair 13 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 32) 8 4 8 10 224
      masks013 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[4]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index005 :
    HoloNaturalRow directData (224 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 224 5 705 (sortPair 11 34) (-1)
  · change directData.holoMaps[224]!.pairNumbers[5]! = 705
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 705 (sortPair 11 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 34) 4 12 4 2 224
      masks011 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[5]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index006 :
    HoloNaturalRow directData (224 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 224 6 476 (sortPair 7 35) (-1)
  · change directData.holoMaps[224]!.pairNumbers[6]! = 476
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 476 (sortPair 7 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 35) 4 8 4 6 224
      masks007 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[6]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index007 :
    HoloNaturalRow directData (224 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 224 7 1247 (sortPair 22 26) (-1)
  · change directData.holoMaps[224]!.pairNumbers[7]! = 1247
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 1247 (sortPair 22 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 26) 2 4 2 10 224
      masks022 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[7]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_row_code224_index008 :
    HoloNaturalRow directData (224 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 224 8 1112 (sortPair 19 29) (-1)
  · change directData.holoMaps[224]!.pairNumbers[8]! = 1112
    rw [holo_numbers_code224]
    decide
  · exact row_decode_of_list_query directData 1112 (sortPair 19 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 29) 2 8 2 6 224
      masks019 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[224]!.signs[8]! = (-1)
    rw [holo_signs_code224]
    decide
  · exact Or.inr rfl

theorem holo_rows_code224 :
    ∀ i : Fin ((holoCoordinates directData).gram 224).dimension,
      HoloRowSound directData (224 : Fin 256) i := by
  apply holo_rows_of_natural directData 224 9 holo_dimension_code224
  intro j
  fin_cases j
  · exact holo_row_code224_index000
  · exact holo_row_code224_index001
  · exact holo_row_code224_index002
  · exact holo_row_code224_index003
  · exact holo_row_code224_index004
  · exact holo_row_code224_index005
  · exact holo_row_code224_index006
  · exact holo_row_code224_index007
  · exact holo_row_code224_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code224_index000 :
    MixedNaturalRow directData (224 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 224 0 237 (3,36) 1
  · change directData.mixedMaps[224]!.pairNumbers[0]! = 237
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,36) 0 8 0 6 224
      masks003 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[0]! = 1
    rw [mixed_signs_code224]
    decide
  · exact Or.inl rfl

theorem mixed_row_code224_index001 :
    MixedNaturalRow directData (224 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 224 1 837 (12,33) 1
  · change directData.mixedMaps[224]!.pairNumbers[1]! = 837
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,33) 0 4 0 10 224
      masks012 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[1]! = 1
    rw [mixed_signs_code224]
    decide
  · exact Or.inl rfl

theorem mixed_row_code224_index002 :
    MixedNaturalRow directData (224 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 224 2 1035 (15,30) 1
  · change directData.mixedMaps[224]!.pairNumbers[2]! = 1035
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,30) 0 12 0 2 224
      masks015 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[2]! = 1
    rw [mixed_signs_code224]
    decide
  · exact Or.inl rfl

theorem mixed_row_code224_index003 :
    MixedNaturalRow directData (224 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 224 3 969 (14,31) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[3]! = 969
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,31) 8 12 8 2 224
      masks014 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[3]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index004 :
    MixedNaturalRow directData (224 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 224 4 903 (13,32) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[4]! = 903
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,32) 8 4 8 10 224
      masks013 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[4]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index005 :
    MixedNaturalRow directData (224 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 224 5 771 (11,34) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[5]! = 771
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,34) 4 12 4 2 224
      masks011 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[5]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index006 :
    MixedNaturalRow directData (224 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 224 6 504 (7,35) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[6]! = 504
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,35) 4 8 4 6 224
      masks007 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[6]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index007 :
    MixedNaturalRow directData (224 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 224 7 2025 (30,15) 1
  · change directData.mixedMaps[224]!.pairNumbers[7]! = 2025
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,15) 0 2 0 12 224
      masks030 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[7]! = 1
    rw [mixed_signs_code224]
    decide
  · exact Or.inl rfl

theorem mixed_row_code224_index008 :
    MixedNaturalRow directData (224 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 224 8 2223 (33,12) 1
  · change directData.mixedMaps[224]!.pairNumbers[8]! = 2223
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,12) 0 10 0 4 224
      masks033 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[8]! = 1
    rw [mixed_signs_code224]
    decide
  · exact Or.inl rfl

theorem mixed_row_code224_index009 :
    MixedNaturalRow directData (224 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 224 9 2157 (32,13) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[9]! = 2157
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,13) 8 10 8 4 224
      masks032 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[9]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index010 :
    MixedNaturalRow directData (224 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 224 10 2091 (31,14) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[10]! = 2091
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,14) 8 2 8 12 224
      masks031 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[10]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index011 :
    MixedNaturalRow directData (224 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 224 11 2415 (36,3) 1
  · change directData.mixedMaps[224]!.pairNumbers[11]! = 2415
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,3) 0 6 0 8 224
      masks036 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[11]! = 1
    rw [mixed_signs_code224]
    decide
  · exact Or.inl rfl

theorem mixed_row_code224_index012 :
    MixedNaturalRow directData (224 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 224 12 2352 (35,7) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[12]! = 2352
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,7) 4 6 4 8 224
      masks035 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[12]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index013 :
    MixedNaturalRow directData (224 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 224 13 2289 (34,11) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[13]! = 2289
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,11) 4 2 4 12 224
      masks034 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[13]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index014 :
    MixedNaturalRow directData (224 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 224 14 1764 (26,22) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[14]! = 1764
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,22) 2 10 2 4 224
      masks026 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[14]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index015 :
    MixedNaturalRow directData (224 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 224 15 1962 (29,19) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[15]! = 1962
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,19) 2 6 2 8 224
      masks029 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[15]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index016 :
    MixedNaturalRow directData (224 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 224 16 1302 (19,29) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[16]! = 1302
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,29) 2 8 2 6 224
      masks019 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[16]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_row_code224_index017 :
    MixedNaturalRow directData (224 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 224 17 1500 (22,26) (-1)
  · change directData.mixedMaps[224]!.pairNumbers[17]! = 1500
    rw [mixed_numbers_code224]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,26) 2 4 2 10 224
      masks022 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[224]!.signs[17]! = (-1)
    rw [mixed_signs_code224]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code224 :
    ∀ i : Fin ((mixedCoordinates directData).gram 224).dimension,
      MixedRowSound directData (224 : Fin 256) i := by
  apply mixed_rows_of_natural directData 224 18 mixed_dimension_code224
  intro j
  fin_cases j
  · exact mixed_row_code224_index000
  · exact mixed_row_code224_index001
  · exact mixed_row_code224_index002
  · exact mixed_row_code224_index003
  · exact mixed_row_code224_index004
  · exact mixed_row_code224_index005
  · exact mixed_row_code224_index006
  · exact mixed_row_code224_index007
  · exact mixed_row_code224_index008
  · exact mixed_row_code224_index009
  · exact mixed_row_code224_index010
  · exact mixed_row_code224_index011
  · exact mixed_row_code224_index012
  · exact mixed_row_code224_index013
  · exact mixed_row_code224_index014
  · exact mixed_row_code224_index015
  · exact mixed_row_code224_index016
  · exact mixed_row_code224_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
