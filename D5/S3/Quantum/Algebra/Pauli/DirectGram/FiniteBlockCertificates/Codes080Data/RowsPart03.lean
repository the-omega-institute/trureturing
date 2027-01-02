/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/RowsPart03.holo_row_code083_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes080Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code083_index000 :
    HoloNaturalRow directData (83 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 83 0 780 (sortPair 12 54) 1
  · change directData.holoMaps[83]!.pairNumbers[0]! = 780
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 780 (sortPair 12 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 54) 0 4 3 1 83
      masks012 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[0]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index001 :
    HoloNaturalRow directData (83 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 83 1 989 (sortPair 16 53) 1
  · change directData.holoMaps[83]!.pairNumbers[1]! = 989
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 989 (sortPair 16 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 53) 2 0 1 5 83
      masks016 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[1]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index002 :
    HoloNaturalRow directData (83 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 83 2 1268 (sortPair 22 47) 1
  · change directData.holoMaps[83]!.pairNumbers[2]! = 1268
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1268 (sortPair 22 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 47) 2 4 1 1 83
      masks022 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[2]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index003 :
    HoloNaturalRow directData (83 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 83 3 1227 (sortPair 21 51) (-1)
  · change directData.holoMaps[83]!.pairNumbers[3]! = 1227
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1227 (sortPair 21 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 51) 6 4 5 1 83
      masks021 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[3]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_row_code083_index004 :
    HoloNaturalRow directData (83 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 83 4 1182 (sortPair 20 52) (-1)
  · change directData.holoMaps[83]!.pairNumbers[4]! = 1182
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1182 (sortPair 20 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 52) 6 0 5 5 83
      masks020 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[4]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_row_code083_index005 :
    HoloNaturalRow directData (83 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 83 5 1564 (sortPair 29 56) 1
  · change directData.holoMaps[83]!.pairNumbers[5]! = 1564
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1564 (sortPair 29 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 56) 2 6 1 3 83
      masks029 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[5]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index006 :
    HoloNaturalRow directData (83 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 83 6 1801 (sortPair 36 55) 1
  · change directData.holoMaps[83]!.pairNumbers[6]! = 1801
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1801 (sortPair 36 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 55) 0 6 3 3 83
      masks036 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[6]! = 1
    rw [holo_signs_code083]
    decide
  · exact Or.inl rfl

theorem holo_row_code083_index007 :
    HoloNaturalRow directData (83 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 83 7 1999 (sortPair 43 64) (-1)
  · change directData.holoMaps[83]!.pairNumbers[7]! = 1999
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 1999 (sortPair 43 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 64) 1 4 2 1 83
      masks043 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[7]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_row_code083_index008 :
    HoloNaturalRow directData (83 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 83 8 2021 (sortPair 44 63) (-1)
  · change directData.holoMaps[83]!.pairNumbers[8]! = 2021
    rw [holo_numbers_code083]
    decide
  · exact row_decode_of_list_query directData 2021 (sortPair 44 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 63) 3 0 0 5 83
      masks044 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[83]!.signs[8]! = (-1)
    rw [holo_signs_code083]
    decide
  · exact Or.inr rfl

theorem holo_rows_code083 :
    ∀ i : Fin ((holoCoordinates directData).gram 83).dimension,
      HoloRowSound directData (83 : Fin 256) i := by
  apply holo_rows_of_natural directData 83 9 holo_dimension_code083
  intro j
  fin_cases j
  · exact holo_row_code083_index000
  · exact holo_row_code083_index001
  · exact holo_row_code083_index002
  · exact holo_row_code083_index003
  · exact holo_row_code083_index004
  · exact holo_row_code083_index005
  · exact holo_row_code083_index006
  · exact holo_row_code083_index007
  · exact holo_row_code083_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code083_index000 :
    MixedNaturalRow directData (83 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 83 0 858 (12,54) 1
  · change directData.mixedMaps[83]!.pairNumbers[0]! = 858
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,54) 0 4 3 1 83
      masks012 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[0]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index001 :
    MixedNaturalRow directData (83 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 83 1 1125 (16,53) 1
  · change directData.mixedMaps[83]!.pairNumbers[1]! = 1125
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,53) 2 0 1 5 83
      masks016 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[1]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index002 :
    MixedNaturalRow directData (83 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 83 2 1521 (22,47) 1
  · change directData.mixedMaps[83]!.pairNumbers[2]! = 1521
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,47) 2 4 1 1 83
      masks022 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[2]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index003 :
    MixedNaturalRow directData (83 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 83 3 1458 (21,51) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[3]! = 1458
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,51) 6 4 5 1 83
      masks021 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[3]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index004 :
    MixedNaturalRow directData (83 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 83 4 1392 (20,52) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[4]! = 1392
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,52) 6 0 5 5 83
      masks020 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[4]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index005 :
    MixedNaturalRow directData (83 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 83 5 1999 (29,56) 1
  · change directData.mixedMaps[83]!.pairNumbers[5]! = 1999
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,56) 2 6 1 3 83
      masks029 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[5]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index006 :
    MixedNaturalRow directData (83 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 83 6 2467 (36,55) 1
  · change directData.mixedMaps[83]!.pairNumbers[6]! = 2467
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,55) 0 6 3 3 83
      masks036 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[6]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index007 :
    MixedNaturalRow directData (83 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 83 7 3171 (47,22) 1
  · change directData.mixedMaps[83]!.pairNumbers[7]! = 3171
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,22) 1 1 2 4 83
      masks047 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[7]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index008 :
    MixedNaturalRow directData (83 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 83 8 3567 (53,16) 1
  · change directData.mixedMaps[83]!.pairNumbers[8]! = 3567
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,16) 1 5 2 0 83
      masks053 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[8]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index009 :
    MixedNaturalRow directData (83 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 83 9 3504 (52,20) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[9]! = 3504
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,20) 5 5 6 0 83
      masks052 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[9]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index010 :
    MixedNaturalRow directData (83 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 83 10 3438 (51,21) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[10]! = 3438
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,21) 5 1 6 4 83
      masks051 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[10]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index011 :
    MixedNaturalRow directData (83 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 83 11 3630 (54,12) 1
  · change directData.mixedMaps[83]!.pairNumbers[11]! = 3630
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,12) 3 1 0 4 83
      masks054 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[11]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index012 :
    MixedNaturalRow directData (83 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 83 12 3721 (55,36) 1
  · change directData.mixedMaps[83]!.pairNumbers[12]! = 3721
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,36) 3 3 0 6 83
      masks055 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[12]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index013 :
    MixedNaturalRow directData (83 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 83 13 3781 (56,29) 1
  · change directData.mixedMaps[83]!.pairNumbers[13]! = 3781
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,29) 1 3 2 6 83
      masks056 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[13]! = 1
    rw [mixed_signs_code083]
    decide
  · exact Or.inl rfl

theorem mixed_row_code083_index014 :
    MixedNaturalRow directData (83 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 83 14 2945 (43,64) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[14]! = 2945
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,64) 1 4 2 1 83
      masks043 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[14]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index015 :
    MixedNaturalRow directData (83 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 83 15 3011 (44,63) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[15]! = 3011
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,63) 3 0 0 5 83
      masks044 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[15]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index016 :
    MixedNaturalRow directData (83 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 83 16 4265 (63,44) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[16]! = 4265
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,44) 0 5 3 0 83
      masks063 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[16]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_row_code083_index017 :
    MixedNaturalRow directData (83 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 83 17 4331 (64,43) (-1)
  · change directData.mixedMaps[83]!.pairNumbers[17]! = 4331
    rw [mixed_numbers_code083]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,43) 2 1 1 4 83
      masks064 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[83]!.signs[17]! = (-1)
    rw [mixed_signs_code083]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code083 :
    ∀ i : Fin ((mixedCoordinates directData).gram 83).dimension,
      MixedRowSound directData (83 : Fin 256) i := by
  apply mixed_rows_of_natural directData 83 18 mixed_dimension_code083
  intro j
  fin_cases j
  · exact mixed_row_code083_index000
  · exact mixed_row_code083_index001
  · exact mixed_row_code083_index002
  · exact mixed_row_code083_index003
  · exact mixed_row_code083_index004
  · exact mixed_row_code083_index005
  · exact mixed_row_code083_index006
  · exact mixed_row_code083_index007
  · exact mixed_row_code083_index008
  · exact mixed_row_code083_index009
  · exact mixed_row_code083_index010
  · exact mixed_row_code083_index011
  · exact mixed_row_code083_index012
  · exact mixed_row_code083_index013
  · exact mixed_row_code083_index014
  · exact mixed_row_code083_index015
  · exact mixed_row_code083_index016
  · exact mixed_row_code083_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
