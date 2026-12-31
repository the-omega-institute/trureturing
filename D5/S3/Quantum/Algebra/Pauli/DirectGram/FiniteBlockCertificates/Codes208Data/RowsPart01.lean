/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart01.holo_row_code209_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code209_index000 :
    HoloNaturalRow directData (209 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 209 0 248 (sortPair 3 53) 1
  · change directData.holoMaps[209]!.pairNumbers[0]! = 248
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 248 (sortPair 3 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 53) 0 8 1 5 209
      masks003 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[0]! = 1
    rw [holo_signs_code209]
    decide
  · exact Or.inl rfl

theorem holo_row_code209_index001 :
    HoloNaturalRow directData (209 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 209 1 776 (sortPair 12 50) 1
  · change directData.holoMaps[209]!.pairNumbers[1]! = 776
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 776 (sortPair 12 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 50) 0 4 1 9 209
      masks012 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[1]! = 1
    rw [holo_signs_code209]
    decide
  · exact Or.inl rfl

theorem holo_row_code209_index002 :
    HoloNaturalRow directData (209 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 209 2 932 (sortPair 15 47) 1
  · change directData.holoMaps[209]!.pairNumbers[2]! = 932
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 932 (sortPair 15 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 47) 0 12 1 1 209
      masks015 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[2]! = 1
    rw [holo_signs_code209]
    decide
  · exact Or.inl rfl

theorem holo_row_code209_index003 :
    HoloNaturalRow directData (209 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 209 3 881 (sortPair 14 48) (-1)
  · change directData.holoMaps[209]!.pairNumbers[3]! = 881
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 881 (sortPair 14 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 48) 8 12 9 1 209
      masks014 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[3]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index004 :
    HoloNaturalRow directData (209 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 209 4 829 (sortPair 13 49) (-1)
  · change directData.holoMaps[209]!.pairNumbers[4]! = 829
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 829 (sortPair 13 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 49) 8 4 9 9 209
      masks013 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[4]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index005 :
    HoloNaturalRow directData (209 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 209 5 722 (sortPair 11 51) (-1)
  · change directData.holoMaps[209]!.pairNumbers[5]! = 722
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 722 (sortPair 11 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 51) 4 12 5 1 209
      masks011 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[5]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index006 :
    HoloNaturalRow directData (209 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 209 6 493 (sortPair 7 52) (-1)
  · change directData.holoMaps[209]!.pairNumbers[6]! = 493
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 493 (sortPair 7 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 52) 4 8 5 5 209
      masks007 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[6]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index007 :
    HoloNaturalRow directData (209 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 209 7 1923 (sortPair 40 63) (-1)
  · change directData.holoMaps[209]!.pairNumbers[7]! = 1923
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 1923 (sortPair 40 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 63) 1 8 0 5 209
      masks040 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[7]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_row_code209_index008 :
    HoloNaturalRow directData (209 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 209 8 1995 (sortPair 43 60) (-1)
  · change directData.holoMaps[209]!.pairNumbers[8]! = 1995
    rw [holo_numbers_code209]
    decide
  · exact row_decode_of_list_query directData 1995 (sortPair 43 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 60) 1 4 0 9 209
      masks043 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[209]!.signs[8]! = (-1)
    rw [holo_signs_code209]
    decide
  · exact Or.inr rfl

theorem holo_rows_code209 :
    ∀ i : Fin ((holoCoordinates directData).gram 209).dimension,
      HoloRowSound directData (209 : Fin 256) i := by
  apply holo_rows_of_natural directData 209 9 holo_dimension_code209
  intro j
  fin_cases j
  · exact holo_row_code209_index000
  · exact holo_row_code209_index001
  · exact holo_row_code209_index002
  · exact holo_row_code209_index003
  · exact holo_row_code209_index004
  · exact holo_row_code209_index005
  · exact holo_row_code209_index006
  · exact holo_row_code209_index007
  · exact holo_row_code209_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code209_index000 :
    MixedNaturalRow directData (209 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 209 0 254 (3,53) 1
  · change directData.mixedMaps[209]!.pairNumbers[0]! = 254
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,53) 0 8 1 5 209
      masks003 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[0]! = 1
    rw [mixed_signs_code209]
    decide
  · exact Or.inl rfl

theorem mixed_row_code209_index001 :
    MixedNaturalRow directData (209 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 209 1 854 (12,50) 1
  · change directData.mixedMaps[209]!.pairNumbers[1]! = 854
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,50) 0 4 1 9 209
      masks012 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[1]! = 1
    rw [mixed_signs_code209]
    decide
  · exact Or.inl rfl

theorem mixed_row_code209_index002 :
    MixedNaturalRow directData (209 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 209 2 1052 (15,47) 1
  · change directData.mixedMaps[209]!.pairNumbers[2]! = 1052
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,47) 0 12 1 1 209
      masks015 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[2]! = 1
    rw [mixed_signs_code209]
    decide
  · exact Or.inl rfl

theorem mixed_row_code209_index003 :
    MixedNaturalRow directData (209 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 209 3 986 (14,48) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[3]! = 986
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,48) 8 12 9 1 209
      masks014 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[3]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index004 :
    MixedNaturalRow directData (209 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 209 4 920 (13,49) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[4]! = 920
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,49) 8 4 9 9 209
      masks013 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[4]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index005 :
    MixedNaturalRow directData (209 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 209 5 788 (11,51) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[5]! = 788
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,51) 4 12 5 1 209
      masks011 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[5]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index006 :
    MixedNaturalRow directData (209 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 209 6 521 (7,52) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[6]! = 521
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,52) 4 8 5 5 209
      masks007 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[6]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index007 :
    MixedNaturalRow directData (209 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 209 7 3164 (47,15) 1
  · change directData.mixedMaps[209]!.pairNumbers[7]! = 3164
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,15) 1 1 0 12 209
      masks047 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[7]! = 1
    rw [mixed_signs_code209]
    decide
  · exact Or.inl rfl

theorem mixed_row_code209_index008 :
    MixedNaturalRow directData (209 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 209 8 3362 (50,12) 1
  · change directData.mixedMaps[209]!.pairNumbers[8]! = 3362
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,12) 1 9 0 4 209
      masks050 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[8]! = 1
    rw [mixed_signs_code209]
    decide
  · exact Or.inl rfl

theorem mixed_row_code209_index009 :
    MixedNaturalRow directData (209 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 209 9 3296 (49,13) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[9]! = 3296
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,13) 9 9 8 4 209
      masks049 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[9]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index010 :
    MixedNaturalRow directData (209 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 209 10 3230 (48,14) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[10]! = 3230
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,14) 9 1 8 12 209
      masks048 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[10]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index011 :
    MixedNaturalRow directData (209 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 209 11 3554 (53,3) 1
  · change directData.mixedMaps[209]!.pairNumbers[11]! = 3554
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,3) 1 5 0 8 209
      masks053 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[11]! = 1
    rw [mixed_signs_code209]
    decide
  · exact Or.inl rfl

theorem mixed_row_code209_index012 :
    MixedNaturalRow directData (209 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 209 12 3491 (52,7) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[12]! = 3491
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,7) 5 5 4 8 209
      masks052 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[12]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index013 :
    MixedNaturalRow directData (209 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 209 13 3428 (51,11) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[13]! = 3428
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,11) 5 1 4 12 209
      masks051 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[13]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index014 :
    MixedNaturalRow directData (209 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 209 14 2743 (40,63) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[14]! = 2743
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,63) 1 8 0 5 209
      masks040 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[14]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index015 :
    MixedNaturalRow directData (209 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 209 15 2941 (43,60) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[15]! = 2941
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,60) 1 4 0 9 209
      masks043 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[15]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index016 :
    MixedNaturalRow directData (209 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 209 16 4063 (60,43) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[16]! = 4063
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,43) 0 9 1 4 209
      masks060 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[16]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_row_code209_index017 :
    MixedNaturalRow directData (209 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 209 17 4261 (63,40) (-1)
  · change directData.mixedMaps[209]!.pairNumbers[17]! = 4261
    rw [mixed_numbers_code209]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,40) 0 5 1 8 209
      masks063 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[209]!.signs[17]! = (-1)
    rw [mixed_signs_code209]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code209 :
    ∀ i : Fin ((mixedCoordinates directData).gram 209).dimension,
      MixedRowSound directData (209 : Fin 256) i := by
  apply mixed_rows_of_natural directData 209 18 mixed_dimension_code209
  intro j
  fin_cases j
  · exact mixed_row_code209_index000
  · exact mixed_row_code209_index001
  · exact mixed_row_code209_index002
  · exact mixed_row_code209_index003
  · exact mixed_row_code209_index004
  · exact mixed_row_code209_index005
  · exact mixed_row_code209_index006
  · exact mixed_row_code209_index007
  · exact mixed_row_code209_index008
  · exact mixed_row_code209_index009
  · exact mixed_row_code209_index010
  · exact mixed_row_code209_index011
  · exact mixed_row_code209_index012
  · exact mixed_row_code209_index013
  · exact mixed_row_code209_index014
  · exact mixed_row_code209_index015
  · exact mixed_row_code209_index016
  · exact mixed_row_code209_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
