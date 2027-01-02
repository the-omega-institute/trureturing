/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart01.holo_row_code066_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code066_index000 :
    HoloNaturalRow directData (66 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 66 0 22 (sortPair 0 22) 1
  · change directData.holoMaps[66]!.pairNumbers[0]! = 22
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 22 (sortPair 0 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 22) 0 0 2 4 66
      masks000 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[0]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index001 :
    HoloNaturalRow directData (66 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 66 1 742 (sortPair 12 16) 1
  · change directData.holoMaps[66]!.pairNumbers[1]! = 742
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 742 (sortPair 12 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 16) 0 4 2 0 66
      masks012 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[1]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index002 :
    HoloNaturalRow directData (66 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 66 2 797 (sortPair 13 17) 1
  · change directData.holoMaps[66]!.pairNumbers[2]! = 797
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 797 (sortPair 13 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 17) 8 4 10 0 66
      masks013 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[2]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index003 :
    HoloNaturalRow directData (66 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 66 3 851 (sortPair 14 18) 1
  · change directData.holoMaps[66]!.pairNumbers[3]! = 851
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 851 (sortPair 14 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 18) 8 12 10 8 66
      masks014 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[3]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index004 :
    HoloNaturalRow directData (66 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 66 4 904 (sortPair 15 19) 1
  · change directData.holoMaps[66]!.pairNumbers[4]! = 904
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 904 (sortPair 15 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 19) 0 12 2 8 66
      masks015 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[4]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index005 :
    HoloNaturalRow directData (66 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 66 5 1979 (sortPair 43 44) 1
  · change directData.holoMaps[66]!.pairNumbers[5]! = 1979
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1979 (sortPair 43 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 44) 1 4 3 0 66
      masks043 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[5]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index006 :
    HoloNaturalRow directData (66 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 66 6 2174 (sortPair 53 54) 1
  · change directData.holoMaps[66]!.pairNumbers[6]! = 2174
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 2174 (sortPair 53 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 53 54) 1 5 3 1 66
      masks053 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[6]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index007 :
    HoloNaturalRow directData (66 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 66 7 2269 (sortPair 63 64) 1
  · change directData.holoMaps[66]!.pairNumbers[7]! = 2269
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 2269 (sortPair 63 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 63 64) 0 5 2 1 66
      masks063 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[7]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index008 :
    HoloNaturalRow directData (66 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 66 8 520 (sortPair 8 20) (-1)
  · change directData.holoMaps[66]!.pairNumbers[8]! = 520
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 520 (sortPair 8 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 20) 4 4 6 0 66
      masks008 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[8]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_row_code066_index009 :
    HoloNaturalRow directData (66 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 66 9 279 (sortPair 4 21) (-1)
  · change directData.holoMaps[66]!.pairNumbers[9]! = 279
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 279 (sortPair 4 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 21) 4 0 6 4 66
      masks004 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[9]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_row_code066_index010 :
    HoloNaturalRow directData (66 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 66 10 1301 (sortPair 23 36) 1
  · change directData.holoMaps[66]!.pairNumbers[10]! = 1301
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1301 (sortPair 23 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 36) 2 2 0 6 66
      masks023 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[10]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index011 :
    HoloNaturalRow directData (66 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 66 11 1538 (sortPair 29 30) 1
  · change directData.holoMaps[66]!.pairNumbers[11]! = 1538
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1538 (sortPair 29 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 30) 2 6 0 2 66
      masks029 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[11]! = 1
    rw [holo_signs_code066]
    decide
  · exact Or.inl rfl

theorem holo_row_code066_index012 :
    HoloNaturalRow directData (66 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 66 12 1504 (sortPair 28 34) (-1)
  · change directData.holoMaps[66]!.pairNumbers[12]! = 1504
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1504 (sortPair 28 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 34) 6 6 4 2 66
      masks028 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[12]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_row_code066_index013 :
    HoloNaturalRow directData (66 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 66 13 1466 (sortPair 27 35) (-1)
  · change directData.holoMaps[66]!.pairNumbers[13]! = 1466
    rw [holo_numbers_code066]
    decide
  · exact row_decode_of_list_query directData 1466 (sortPair 27 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 35) 6 2 4 6 66
      masks027 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[66]!.signs[13]! = (-1)
    rw [holo_signs_code066]
    decide
  · exact Or.inr rfl

theorem holo_rows_code066 :
    ∀ i : Fin ((holoCoordinates directData).gram 66).dimension,
      HoloRowSound directData (66 : Fin 256) i := by
  apply holo_rows_of_natural directData 66 14 holo_dimension_code066
  intro j
  fin_cases j
  · exact holo_row_code066_index000
  · exact holo_row_code066_index001
  · exact holo_row_code066_index002
  · exact holo_row_code066_index003
  · exact holo_row_code066_index004
  · exact holo_row_code066_index005
  · exact holo_row_code066_index006
  · exact holo_row_code066_index007
  · exact holo_row_code066_index008
  · exact holo_row_code066_index009
  · exact holo_row_code066_index010
  · exact holo_row_code066_index011
  · exact holo_row_code066_index012
  · exact holo_row_code066_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code066_index000 :
    MixedNaturalRow directData (66 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 66 0 22 (0,22) 1
  · change directData.mixedMaps[66]!.pairNumbers[0]! = 22
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,22) 0 0 2 4 66
      masks000 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[0]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index001 :
    MixedNaturalRow directData (66 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 66 1 820 (12,16) 1
  · change directData.mixedMaps[66]!.pairNumbers[1]! = 820
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,16) 0 4 2 0 66
      masks012 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[1]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index002 :
    MixedNaturalRow directData (66 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 66 2 888 (13,17) 1
  · change directData.mixedMaps[66]!.pairNumbers[2]! = 888
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,17) 8 4 10 0 66
      masks013 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[2]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index003 :
    MixedNaturalRow directData (66 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 66 3 956 (14,18) 1
  · change directData.mixedMaps[66]!.pairNumbers[3]! = 956
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,18) 8 12 10 8 66
      masks014 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[3]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index004 :
    MixedNaturalRow directData (66 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 66 4 1024 (15,19) 1
  · change directData.mixedMaps[66]!.pairNumbers[4]! = 1024
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,19) 0 12 2 8 66
      masks015 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[4]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index005 :
    MixedNaturalRow directData (66 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 66 5 2925 (43,44) 1
  · change directData.mixedMaps[66]!.pairNumbers[5]! = 2925
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,44) 1 4 3 0 66
      masks043 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[5]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index006 :
    MixedNaturalRow directData (66 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 66 6 3605 (53,54) 1
  · change directData.mixedMaps[66]!.pairNumbers[6]! = 3605
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,54) 1 5 3 1 66
      masks053 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[6]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index007 :
    MixedNaturalRow directData (66 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 66 7 4285 (63,64) 1
  · change directData.mixedMaps[66]!.pairNumbers[7]! = 4285
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,64) 0 5 2 1 66
      masks063 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[7]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index008 :
    MixedNaturalRow directData (66 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 66 8 556 (8,20) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[8]! = 556
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,20) 4 4 6 0 66
      masks008 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[8]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index009 :
    MixedNaturalRow directData (66 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 66 9 289 (4,21) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[9]! = 289
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,21) 4 0 6 4 66
      masks004 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[9]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index010 :
    MixedNaturalRow directData (66 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 66 10 1084 (16,12) 1
  · change directData.mixedMaps[66]!.pairNumbers[10]! = 1084
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,12) 2 0 0 4 66
      masks016 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[10]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index011 :
    MixedNaturalRow directData (66 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 66 11 1152 (17,13) 1
  · change directData.mixedMaps[66]!.pairNumbers[11]! = 1152
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,13) 10 0 8 4 66
      masks017 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[11]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index012 :
    MixedNaturalRow directData (66 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 66 12 1220 (18,14) 1
  · change directData.mixedMaps[66]!.pairNumbers[12]! = 1220
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,14) 10 8 8 12 66
      masks018 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[12]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index013 :
    MixedNaturalRow directData (66 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 66 13 1288 (19,15) 1
  · change directData.mixedMaps[66]!.pairNumbers[13]! = 1288
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,15) 2 8 0 12 66
      masks019 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[13]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index014 :
    MixedNaturalRow directData (66 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 66 14 2991 (44,43) 1
  · change directData.mixedMaps[66]!.pairNumbers[14]! = 2991
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,43) 3 0 1 4 66
      masks044 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[14]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index015 :
    MixedNaturalRow directData (66 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 66 15 3671 (54,53) 1
  · change directData.mixedMaps[66]!.pairNumbers[15]! = 3671
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,53) 3 1 1 5 66
      masks054 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[15]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index016 :
    MixedNaturalRow directData (66 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 66 16 4351 (64,63) 1
  · change directData.mixedMaps[66]!.pairNumbers[16]! = 4351
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,63) 2 1 0 5 66
      masks064 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[16]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index017 :
    MixedNaturalRow directData (66 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 66 17 1474 (22,0) 1
  · change directData.mixedMaps[66]!.pairNumbers[17]! = 1474
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,0) 2 4 0 0 66
      masks022 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[17]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index018 :
    MixedNaturalRow directData (66 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 66 18 1411 (21,4) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[18]! = 1411
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,4) 6 4 4 0 66
      masks021 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[18]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index019 :
    MixedNaturalRow directData (66 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 66 19 1348 (20,8) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[19]! = 1348
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,8) 6 0 4 4 66
      masks020 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[19]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index020 :
    MixedNaturalRow directData (66 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 66 20 1577 (23,36) 1
  · change directData.mixedMaps[66]!.pairNumbers[20]! = 1577
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,36) 2 2 0 6 66
      masks023 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[20]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index021 :
    MixedNaturalRow directData (66 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 66 21 1973 (29,30) 1
  · change directData.mixedMaps[66]!.pairNumbers[21]! = 1973
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,30) 2 6 0 2 66
      masks029 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[21]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index022 :
    MixedNaturalRow directData (66 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 66 22 1910 (28,34) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[22]! = 1910
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,34) 6 6 4 2 66
      masks028 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[22]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index023 :
    MixedNaturalRow directData (66 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 66 23 1844 (27,35) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[23]! = 1844
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,35) 6 2 4 6 66
      masks027 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[23]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index024 :
    MixedNaturalRow directData (66 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 66 24 2039 (30,29) 1
  · change directData.mixedMaps[66]!.pairNumbers[24]! = 2039
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,29) 0 2 2 6 66
      masks030 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[24]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index025 :
    MixedNaturalRow directData (66 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 66 25 2435 (36,23) 1
  · change directData.mixedMaps[66]!.pairNumbers[25]! = 2435
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,23) 0 6 2 2 66
      masks036 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[25]! = 1
    rw [mixed_signs_code066]
    decide
  · exact Or.inl rfl

theorem mixed_row_code066_index026 :
    MixedNaturalRow directData (66 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 66 26 2372 (35,27) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[26]! = 2372
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,27) 4 6 6 2 66
      masks035 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[26]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_row_code066_index027 :
    MixedNaturalRow directData (66 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 66 27 2306 (34,28) (-1)
  · change directData.mixedMaps[66]!.pairNumbers[27]! = 2306
    rw [mixed_numbers_code066]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,28) 4 2 6 6 66
      masks034 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[66]!.signs[27]! = (-1)
    rw [mixed_signs_code066]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code066 :
    ∀ i : Fin ((mixedCoordinates directData).gram 66).dimension,
      MixedRowSound directData (66 : Fin 256) i := by
  apply mixed_rows_of_natural directData 66 28 mixed_dimension_code066
  intro j
  fin_cases j
  · exact mixed_row_code066_index000
  · exact mixed_row_code066_index001
  · exact mixed_row_code066_index002
  · exact mixed_row_code066_index003
  · exact mixed_row_code066_index004
  · exact mixed_row_code066_index005
  · exact mixed_row_code066_index006
  · exact mixed_row_code066_index007
  · exact mixed_row_code066_index008
  · exact mixed_row_code066_index009
  · exact mixed_row_code066_index010
  · exact mixed_row_code066_index011
  · exact mixed_row_code066_index012
  · exact mixed_row_code066_index013
  · exact mixed_row_code066_index014
  · exact mixed_row_code066_index015
  · exact mixed_row_code066_index016
  · exact mixed_row_code066_index017
  · exact mixed_row_code066_index018
  · exact mixed_row_code066_index019
  · exact mixed_row_code066_index020
  · exact mixed_row_code066_index021
  · exact mixed_row_code066_index022
  · exact mixed_row_code066_index023
  · exact mixed_row_code066_index024
  · exact mixed_row_code066_index025
  · exact mixed_row_code066_index026
  · exact mixed_row_code066_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
