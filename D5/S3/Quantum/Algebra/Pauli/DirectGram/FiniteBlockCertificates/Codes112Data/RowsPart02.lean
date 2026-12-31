/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/RowsPart02.holo_row_code114_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes112Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code114_index000 :
    HoloNaturalRow directData (114 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 114 0 791 (sortPair 12 65) 1
  · change directData.holoMaps[114]!.pairNumbers[0]! = 791
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 791 (sortPair 12 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 65) 0 4 2 3 114
      masks012 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[0]! = 1
    rw [holo_signs_code114]
    decide
  · exact Or.inl rfl

theorem holo_row_code114_index001 :
    HoloNaturalRow directData (114 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 114 1 1328 (sortPair 23 63) 1
  · change directData.holoMaps[114]!.pairNumbers[1]! = 1328
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1328 (sortPair 23 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 63) 2 2 0 5 114
      masks023 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[1]! = 1
    rw [holo_signs_code114]
    decide
  · exact Or.inl rfl

theorem holo_row_code114_index002 :
    HoloNaturalRow directData (114 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 114 2 1565 (sortPair 29 57) 1
  · change directData.holoMaps[114]!.pairNumbers[2]! = 1565
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1565 (sortPair 29 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 57) 2 6 0 1 114
      masks029 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[2]! = 1
    rw [holo_signs_code114]
    decide
  · exact Or.inl rfl

theorem holo_row_code114_index003 :
    HoloNaturalRow directData (114 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 114 3 1531 (sortPair 28 61) (-1)
  · change directData.holoMaps[114]!.pairNumbers[3]! = 1531
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1531 (sortPair 28 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 61) 6 6 4 1 114
      masks028 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[3]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index004 :
    HoloNaturalRow directData (114 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 114 4 1493 (sortPair 27 62) (-1)
  · change directData.holoMaps[114]!.pairNumbers[4]! = 1493
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1493 (sortPair 27 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 62) 6 2 4 5 114
      masks027 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[4]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index005 :
    HoloNaturalRow directData (114 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 114 5 1287 (sortPair 22 66) (-1)
  · change directData.holoMaps[114]!.pairNumbers[5]! = 1287
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1287 (sortPair 22 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 66) 2 4 0 3 114
      masks022 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[5]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index006 :
    HoloNaturalRow directData (114 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 114 6 1810 (sortPair 36 64) (-1)
  · change directData.holoMaps[114]!.pairNumbers[6]! = 1810
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1810 (sortPair 36 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 64) 0 6 2 1 114
      masks036 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[6]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index007 :
    HoloNaturalRow directData (114 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 114 7 2033 (sortPair 45 53) (-1)
  · change directData.holoMaps[114]!.pairNumbers[7]! = 2033
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 2033 (sortPair 45 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 53) 3 2 1 5 114
      masks045 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[7]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_row_code114_index008 :
    HoloNaturalRow directData (114 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 114 8 1990 (sortPair 43 55) (-1)
  · change directData.holoMaps[114]!.pairNumbers[8]! = 1990
    rw [holo_numbers_code114]
    decide
  · exact row_decode_of_list_query directData 1990 (sortPair 43 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 55) 1 4 3 3 114
      masks043 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[114]!.signs[8]! = (-1)
    rw [holo_signs_code114]
    decide
  · exact Or.inr rfl

theorem holo_rows_code114 :
    ∀ i : Fin ((holoCoordinates directData).gram 114).dimension,
      HoloRowSound directData (114 : Fin 256) i := by
  apply holo_rows_of_natural directData 114 9 holo_dimension_code114
  intro j
  fin_cases j
  · exact holo_row_code114_index000
  · exact holo_row_code114_index001
  · exact holo_row_code114_index002
  · exact holo_row_code114_index003
  · exact holo_row_code114_index004
  · exact holo_row_code114_index005
  · exact holo_row_code114_index006
  · exact holo_row_code114_index007
  · exact holo_row_code114_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code114_index000 :
    MixedNaturalRow directData (114 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 114 0 869 (12,65) 1
  · change directData.mixedMaps[114]!.pairNumbers[0]! = 869
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,65) 0 4 2 3 114
      masks012 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[0]! = 1
    rw [mixed_signs_code114]
    decide
  · exact Or.inl rfl

theorem mixed_row_code114_index001 :
    MixedNaturalRow directData (114 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 114 1 1604 (23,63) 1
  · change directData.mixedMaps[114]!.pairNumbers[1]! = 1604
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,63) 2 2 0 5 114
      masks023 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[1]! = 1
    rw [mixed_signs_code114]
    decide
  · exact Or.inl rfl

theorem mixed_row_code114_index002 :
    MixedNaturalRow directData (114 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 114 2 2000 (29,57) 1
  · change directData.mixedMaps[114]!.pairNumbers[2]! = 2000
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,57) 2 6 0 1 114
      masks029 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[2]! = 1
    rw [mixed_signs_code114]
    decide
  · exact Or.inl rfl

theorem mixed_row_code114_index003 :
    MixedNaturalRow directData (114 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 114 3 1937 (28,61) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[3]! = 1937
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,61) 6 6 4 1 114
      masks028 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[3]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index004 :
    MixedNaturalRow directData (114 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 114 4 1871 (27,62) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[4]! = 1871
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,62) 6 2 4 5 114
      masks027 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[4]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index005 :
    MixedNaturalRow directData (114 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 114 5 1540 (22,66) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[5]! = 1540
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,66) 2 4 0 3 114
      masks022 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[5]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index006 :
    MixedNaturalRow directData (114 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 114 6 2476 (36,64) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[6]! = 2476
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,64) 0 6 2 1 114
      masks036 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[6]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index007 :
    MixedNaturalRow directData (114 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 114 7 3848 (57,29) 1
  · change directData.mixedMaps[114]!.pairNumbers[7]! = 3848
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,29) 0 1 2 6 114
      masks057 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[7]! = 1
    rw [mixed_signs_code114]
    decide
  · exact Or.inl rfl

theorem mixed_row_code114_index008 :
    MixedNaturalRow directData (114 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 114 8 4244 (63,23) 1
  · change directData.mixedMaps[114]!.pairNumbers[8]! = 4244
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,23) 0 5 2 2 114
      masks063 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[8]! = 1
    rw [mixed_signs_code114]
    decide
  · exact Or.inl rfl

theorem mixed_row_code114_index009 :
    MixedNaturalRow directData (114 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 114 9 4181 (62,27) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[9]! = 4181
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,27) 4 5 6 2 114
      masks062 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[9]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index010 :
    MixedNaturalRow directData (114 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 114 10 4115 (61,28) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[10]! = 4115
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,28) 4 1 6 6 114
      masks061 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[10]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index011 :
    MixedNaturalRow directData (114 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 114 11 4367 (65,12) 1
  · change directData.mixedMaps[114]!.pairNumbers[11]! = 4367
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,12) 2 3 0 4 114
      masks065 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[11]! = 1
    rw [mixed_signs_code114]
    decide
  · exact Or.inl rfl

theorem mixed_row_code114_index012 :
    MixedNaturalRow directData (114 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 114 12 4324 (64,36) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[12]! = 4324
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,36) 2 1 0 6 114
      masks064 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[12]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index013 :
    MixedNaturalRow directData (114 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 114 13 4444 (66,22) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[13]! = 4444
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,22) 0 3 2 4 114
      masks066 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[13]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index014 :
    MixedNaturalRow directData (114 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 114 14 3596 (53,45) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[14]! = 3596
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,45) 1 5 3 2 114
      masks053 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[14]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index015 :
    MixedNaturalRow directData (114 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 114 15 3728 (55,43) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[15]! = 3728
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,43) 3 3 1 4 114
      masks055 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[15]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index016 :
    MixedNaturalRow directData (114 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 114 16 2936 (43,55) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[16]! = 2936
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,55) 1 4 3 3 114
      masks043 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[16]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_row_code114_index017 :
    MixedNaturalRow directData (114 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 114 17 3068 (45,53) (-1)
  · change directData.mixedMaps[114]!.pairNumbers[17]! = 3068
    rw [mixed_numbers_code114]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,53) 3 2 1 5 114
      masks045 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[114]!.signs[17]! = (-1)
    rw [mixed_signs_code114]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code114 :
    ∀ i : Fin ((mixedCoordinates directData).gram 114).dimension,
      MixedRowSound directData (114 : Fin 256) i := by
  apply mixed_rows_of_natural directData 114 18 mixed_dimension_code114
  intro j
  fin_cases j
  · exact mixed_row_code114_index000
  · exact mixed_row_code114_index001
  · exact mixed_row_code114_index002
  · exact mixed_row_code114_index003
  · exact mixed_row_code114_index004
  · exact mixed_row_code114_index005
  · exact mixed_row_code114_index006
  · exact mixed_row_code114_index007
  · exact mixed_row_code114_index008
  · exact mixed_row_code114_index009
  · exact mixed_row_code114_index010
  · exact mixed_row_code114_index011
  · exact mixed_row_code114_index012
  · exact mixed_row_code114_index013
  · exact mixed_row_code114_index014
  · exact mixed_row_code114_index015
  · exact mixed_row_code114_index016
  · exact mixed_row_code114_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
