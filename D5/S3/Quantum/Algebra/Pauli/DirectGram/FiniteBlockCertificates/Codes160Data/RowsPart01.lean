/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart01.holo_row_code161_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code161_index000 :
    HoloNaturalRow directData (161 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 161 0 241 (sortPair 3 46) 1
  · change directData.holoMaps[161]!.pairNumbers[0]! = 241
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 241 (sortPair 3 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 46) 0 8 1 2 161
      masks003 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[0]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index001 :
    HoloNaturalRow directData (161 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 161 1 1585 (sortPair 30 40) 1
  · change directData.holoMaps[161]!.pairNumbers[1]! = 1585
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1585 (sortPair 30 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 40) 0 2 1 8 161
      masks030 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[1]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index002 :
    HoloNaturalRow directData (161 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 161 2 1687 (sortPair 33 37) 1
  · change directData.holoMaps[161]!.pairNumbers[2]! = 1687
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1687 (sortPair 33 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 37) 0 10 1 0 161
      masks033 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[2]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index003 :
    HoloNaturalRow directData (161 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 161 3 1654 (sortPair 32 38) (-1)
  · change directData.holoMaps[161]!.pairNumbers[3]! = 1654
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1654 (sortPair 32 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 38) 8 10 9 0 161
      masks032 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[3]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index004 :
    HoloNaturalRow directData (161 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 161 4 1620 (sortPair 31 39) (-1)
  · change directData.holoMaps[161]!.pairNumbers[4]! = 1620
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1620 (sortPair 31 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 39) 8 2 9 8 161
      masks031 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[4]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index005 :
    HoloNaturalRow directData (161 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 161 5 1435 (sortPair 26 44) (-1)
  · change directData.holoMaps[161]!.pairNumbers[5]! = 1435
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1435 (sortPair 26 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 44) 2 10 3 0 161
      masks026 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[5]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index006 :
    HoloNaturalRow directData (161 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 161 6 1128 (sortPair 19 45) (-1)
  · change directData.holoMaps[161]!.pairNumbers[6]! = 1128
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 1128 (sortPair 19 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 19 45) 2 8 3 2 161
      masks019 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[6]! = (-1)
    rw [holo_signs_code161]
    decide
  · exact Or.inr rfl

theorem holo_row_code161_index007 :
    HoloNaturalRow directData (161 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 161 7 2141 (sortPair 50 66) 1
  · change directData.holoMaps[161]!.pairNumbers[7]! = 2141
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 2141 (sortPair 50 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 50 66) 1 9 0 3 161
      masks050 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[7]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_row_code161_index008 :
    HoloNaturalRow directData (161 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 161 8 2216 (sortPair 56 60) 1
  · change directData.holoMaps[161]!.pairNumbers[8]! = 2216
    rw [holo_numbers_code161]
    decide
  · exact row_decode_of_list_query directData 2216 (sortPair 56 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 60) 1 3 0 9 161
      masks056 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[161]!.signs[8]! = 1
    rw [holo_signs_code161]
    decide
  · exact Or.inl rfl

theorem holo_rows_code161 :
    ∀ i : Fin ((holoCoordinates directData).gram 161).dimension,
      HoloRowSound directData (161 : Fin 256) i := by
  apply holo_rows_of_natural directData 161 9 holo_dimension_code161
  intro j
  fin_cases j
  · exact holo_row_code161_index000
  · exact holo_row_code161_index001
  · exact holo_row_code161_index002
  · exact holo_row_code161_index003
  · exact holo_row_code161_index004
  · exact holo_row_code161_index005
  · exact holo_row_code161_index006
  · exact holo_row_code161_index007
  · exact holo_row_code161_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code161_index000 :
    MixedNaturalRow directData (161 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 161 0 247 (3,46) 1
  · change directData.mixedMaps[161]!.pairNumbers[0]! = 247
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,46) 0 8 1 2 161
      masks003 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[0]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index001 :
    MixedNaturalRow directData (161 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 161 1 2050 (30,40) 1
  · change directData.mixedMaps[161]!.pairNumbers[1]! = 2050
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,40) 0 2 1 8 161
      masks030 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[1]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index002 :
    MixedNaturalRow directData (161 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 161 2 2248 (33,37) 1
  · change directData.mixedMaps[161]!.pairNumbers[2]! = 2248
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,37) 0 10 1 0 161
      masks033 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[2]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index003 :
    MixedNaturalRow directData (161 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 161 3 2182 (32,38) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[3]! = 2182
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,38) 8 10 9 0 161
      masks032 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[3]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index004 :
    MixedNaturalRow directData (161 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 161 4 2116 (31,39) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[4]! = 2116
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,39) 8 2 9 8 161
      masks031 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[4]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index005 :
    MixedNaturalRow directData (161 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 161 5 1786 (26,44) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[5]! = 1786
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,44) 2 10 3 0 161
      masks026 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[5]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index006 :
    MixedNaturalRow directData (161 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 161 6 1318 (19,45) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[6]! = 1318
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,45) 2 8 3 2 161
      masks019 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[6]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index007 :
    MixedNaturalRow directData (161 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 161 7 2512 (37,33) 1
  · change directData.mixedMaps[161]!.pairNumbers[7]! = 2512
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,33) 1 0 0 10 161
      masks037 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[7]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index008 :
    MixedNaturalRow directData (161 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 161 8 2710 (40,30) 1
  · change directData.mixedMaps[161]!.pairNumbers[8]! = 2710
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,30) 1 8 0 2 161
      masks040 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[8]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index009 :
    MixedNaturalRow directData (161 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 161 9 2644 (39,31) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[9]! = 2644
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,31) 9 8 8 2 161
      masks039 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[9]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index010 :
    MixedNaturalRow directData (161 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 161 10 2578 (38,32) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[10]! = 2578
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,32) 9 0 8 10 161
      masks038 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[10]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index011 :
    MixedNaturalRow directData (161 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 161 11 3085 (46,3) 1
  · change directData.mixedMaps[161]!.pairNumbers[11]! = 3085
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,3) 1 2 0 8 161
      masks046 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[11]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index012 :
    MixedNaturalRow directData (161 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 161 12 3034 (45,19) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[12]! = 3034
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,19) 3 2 2 8 161
      masks045 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[12]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index013 :
    MixedNaturalRow directData (161 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 161 13 2974 (44,26) (-1)
  · change directData.mixedMaps[161]!.pairNumbers[13]! = 2974
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,26) 3 0 2 10 161
      masks044 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[13]! = (-1)
    rw [mixed_signs_code161]
    decide
  · exact Or.inr rfl

theorem mixed_row_code161_index014 :
    MixedNaturalRow directData (161 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 161 14 3416 (50,66) 1
  · change directData.mixedMaps[161]!.pairNumbers[14]! = 3416
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,66) 1 9 0 3 161
      masks050 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[14]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index015 :
    MixedNaturalRow directData (161 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 161 15 3812 (56,60) 1
  · change directData.mixedMaps[161]!.pairNumbers[15]! = 3812
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,60) 1 3 0 9 161
      masks056 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[15]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index016 :
    MixedNaturalRow directData (161 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 161 16 4076 (60,56) 1
  · change directData.mixedMaps[161]!.pairNumbers[16]! = 4076
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,56) 0 9 1 3 161
      masks060 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[16]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_row_code161_index017 :
    MixedNaturalRow directData (161 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 161 17 4472 (66,50) 1
  · change directData.mixedMaps[161]!.pairNumbers[17]! = 4472
    rw [mixed_numbers_code161]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,50) 0 3 1 9 161
      masks066 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[161]!.signs[17]! = 1
    rw [mixed_signs_code161]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code161 :
    ∀ i : Fin ((mixedCoordinates directData).gram 161).dimension,
      MixedRowSound directData (161 : Fin 256) i := by
  apply mixed_rows_of_natural directData 161 18 mixed_dimension_code161
  intro j
  fin_cases j
  · exact mixed_row_code161_index000
  · exact mixed_row_code161_index001
  · exact mixed_row_code161_index002
  · exact mixed_row_code161_index003
  · exact mixed_row_code161_index004
  · exact mixed_row_code161_index005
  · exact mixed_row_code161_index006
  · exact mixed_row_code161_index007
  · exact mixed_row_code161_index008
  · exact mixed_row_code161_index009
  · exact mixed_row_code161_index010
  · exact mixed_row_code161_index011
  · exact mixed_row_code161_index012
  · exact mixed_row_code161_index013
  · exact mixed_row_code161_index014
  · exact mixed_row_code161_index015
  · exact mixed_row_code161_index016
  · exact mixed_row_code161_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
