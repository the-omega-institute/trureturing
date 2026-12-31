/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart02.holo_row_code226_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code226_index000 :
    HoloNaturalRow directData (226 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 226 0 224 (sortPair 3 29) 1
  · change directData.holoMaps[226]!.pairNumbers[0]! = 224
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 224 (sortPair 3 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 29) 0 8 2 6 226
      masks003 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[0]! = 1
    rw [holo_signs_code226]
    decide
  · exact Or.inl rfl

theorem holo_row_code226_index001 :
    HoloNaturalRow directData (226 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 226 1 752 (sortPair 12 26) 1
  · change directData.holoMaps[226]!.pairNumbers[1]! = 752
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 752 (sortPair 12 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 26) 0 4 2 10 226
      masks012 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[1]! = 1
    rw [holo_signs_code226]
    decide
  · exact Or.inl rfl

theorem holo_row_code226_index002 :
    HoloNaturalRow directData (226 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 226 2 908 (sortPair 15 23) 1
  · change directData.holoMaps[226]!.pairNumbers[2]! = 908
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 908 (sortPair 15 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 23) 0 12 2 2 226
      masks015 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[2]! = 1
    rw [holo_signs_code226]
    decide
  · exact Or.inl rfl

theorem holo_row_code226_index003 :
    HoloNaturalRow directData (226 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 226 3 857 (sortPair 14 24) (-1)
  · change directData.holoMaps[226]!.pairNumbers[3]! = 857
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 857 (sortPair 14 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 24) 8 12 10 2 226
      masks014 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[3]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index004 :
    HoloNaturalRow directData (226 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 226 4 805 (sortPair 13 25) (-1)
  · change directData.holoMaps[226]!.pairNumbers[4]! = 805
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 805 (sortPair 13 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 25) 8 4 10 10 226
      masks013 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[4]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index005 :
    HoloNaturalRow directData (226 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 226 5 698 (sortPair 11 27) (-1)
  · change directData.holoMaps[226]!.pairNumbers[5]! = 698
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 698 (sortPair 11 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 27) 4 12 6 2 226
      masks011 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[5]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index006 :
    HoloNaturalRow directData (226 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 226 6 469 (sortPair 7 28) (-1)
  · change directData.holoMaps[226]!.pairNumbers[6]! = 469
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 469 (sortPair 7 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 28) 4 8 6 6 226
      masks007 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[6]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index007 :
    HoloNaturalRow directData (226 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 226 7 1119 (sortPair 19 36) (-1)
  · change directData.holoMaps[226]!.pairNumbers[7]! = 1119
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 1119 (sortPair 19 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 36) 2 8 0 6 226
      masks019 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[7]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_row_code226_index008 :
    HoloNaturalRow directData (226 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 226 8 1254 (sortPair 22 33) (-1)
  · change directData.holoMaps[226]!.pairNumbers[8]! = 1254
    rw [holo_numbers_code226]
    decide
  · exact row_decode_of_list_query directData 1254 (sortPair 22 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 33) 2 4 0 10 226
      masks022 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[226]!.signs[8]! = (-1)
    rw [holo_signs_code226]
    decide
  · exact Or.inr rfl

theorem holo_rows_code226 :
    ∀ i : Fin ((holoCoordinates directData).gram 226).dimension,
      HoloRowSound directData (226 : Fin 256) i := by
  apply holo_rows_of_natural directData 226 9 holo_dimension_code226
  intro j
  fin_cases j
  · exact holo_row_code226_index000
  · exact holo_row_code226_index001
  · exact holo_row_code226_index002
  · exact holo_row_code226_index003
  · exact holo_row_code226_index004
  · exact holo_row_code226_index005
  · exact holo_row_code226_index006
  · exact holo_row_code226_index007
  · exact holo_row_code226_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code226_index000 :
    MixedNaturalRow directData (226 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 226 0 230 (3,29) 1
  · change directData.mixedMaps[226]!.pairNumbers[0]! = 230
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,29) 0 8 2 6 226
      masks003 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[0]! = 1
    rw [mixed_signs_code226]
    decide
  · exact Or.inl rfl

theorem mixed_row_code226_index001 :
    MixedNaturalRow directData (226 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 226 1 830 (12,26) 1
  · change directData.mixedMaps[226]!.pairNumbers[1]! = 830
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,26) 0 4 2 10 226
      masks012 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[1]! = 1
    rw [mixed_signs_code226]
    decide
  · exact Or.inl rfl

theorem mixed_row_code226_index002 :
    MixedNaturalRow directData (226 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 226 2 1028 (15,23) 1
  · change directData.mixedMaps[226]!.pairNumbers[2]! = 1028
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,23) 0 12 2 2 226
      masks015 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[2]! = 1
    rw [mixed_signs_code226]
    decide
  · exact Or.inl rfl

theorem mixed_row_code226_index003 :
    MixedNaturalRow directData (226 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 226 3 962 (14,24) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[3]! = 962
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,24) 8 12 10 2 226
      masks014 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[3]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index004 :
    MixedNaturalRow directData (226 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 226 4 896 (13,25) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[4]! = 896
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,25) 8 4 10 10 226
      masks013 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[4]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index005 :
    MixedNaturalRow directData (226 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 226 5 764 (11,27) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[5]! = 764
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,27) 4 12 6 2 226
      masks011 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[5]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index006 :
    MixedNaturalRow directData (226 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 226 6 497 (7,28) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[6]! = 497
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,28) 4 8 6 6 226
      masks007 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[6]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index007 :
    MixedNaturalRow directData (226 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 226 7 1556 (23,15) 1
  · change directData.mixedMaps[226]!.pairNumbers[7]! = 1556
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,15) 2 2 0 12 226
      masks023 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[7]! = 1
    rw [mixed_signs_code226]
    decide
  · exact Or.inl rfl

theorem mixed_row_code226_index008 :
    MixedNaturalRow directData (226 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 226 8 1754 (26,12) 1
  · change directData.mixedMaps[226]!.pairNumbers[8]! = 1754
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,12) 2 10 0 4 226
      masks026 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[8]! = 1
    rw [mixed_signs_code226]
    decide
  · exact Or.inl rfl

theorem mixed_row_code226_index009 :
    MixedNaturalRow directData (226 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 226 9 1688 (25,13) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[9]! = 1688
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,13) 10 10 8 4 226
      masks025 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[9]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index010 :
    MixedNaturalRow directData (226 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 226 10 1622 (24,14) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[10]! = 1622
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,14) 10 2 8 12 226
      masks024 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[10]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index011 :
    MixedNaturalRow directData (226 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 226 11 1946 (29,3) 1
  · change directData.mixedMaps[226]!.pairNumbers[11]! = 1946
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,3) 2 6 0 8 226
      masks029 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[11]! = 1
    rw [mixed_signs_code226]
    decide
  · exact Or.inl rfl

theorem mixed_row_code226_index012 :
    MixedNaturalRow directData (226 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 226 12 1883 (28,7) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[12]! = 1883
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,7) 6 6 4 8 226
      masks028 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[12]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index013 :
    MixedNaturalRow directData (226 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 226 13 1820 (27,11) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[13]! = 1820
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,11) 6 2 4 12 226
      masks027 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[13]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index014 :
    MixedNaturalRow directData (226 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 226 14 1309 (19,36) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[14]! = 1309
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,36) 2 8 0 6 226
      masks019 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[14]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index015 :
    MixedNaturalRow directData (226 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 226 15 1507 (22,33) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[15]! = 1507
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,33) 2 4 0 10 226
      masks022 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[15]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index016 :
    MixedNaturalRow directData (226 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 226 16 2233 (33,22) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[16]! = 2233
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,22) 0 10 2 4 226
      masks033 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[16]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_row_code226_index017 :
    MixedNaturalRow directData (226 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 226 17 2431 (36,19) (-1)
  · change directData.mixedMaps[226]!.pairNumbers[17]! = 2431
    rw [mixed_numbers_code226]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,19) 0 6 2 8 226
      masks036 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[226]!.signs[17]! = (-1)
    rw [mixed_signs_code226]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code226 :
    ∀ i : Fin ((mixedCoordinates directData).gram 226).dimension,
      MixedRowSound directData (226 : Fin 256) i := by
  apply mixed_rows_of_natural directData 226 18 mixed_dimension_code226
  intro j
  fin_cases j
  · exact mixed_row_code226_index000
  · exact mixed_row_code226_index001
  · exact mixed_row_code226_index002
  · exact mixed_row_code226_index003
  · exact mixed_row_code226_index004
  · exact mixed_row_code226_index005
  · exact mixed_row_code226_index006
  · exact mixed_row_code226_index007
  · exact mixed_row_code226_index008
  · exact mixed_row_code226_index009
  · exact mixed_row_code226_index010
  · exact mixed_row_code226_index011
  · exact mixed_row_code226_index012
  · exact mixed_row_code226_index013
  · exact mixed_row_code226_index014
  · exact mixed_row_code226_index015
  · exact mixed_row_code226_index016
  · exact mixed_row_code226_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
