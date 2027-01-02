/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart06.holo_row_code054_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code054_index000 :
    HoloNaturalRow directData (54 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 54 0 323 (sortPair 4 65) 1
  · change directData.holoMaps[54]!.pairNumbers[0]! = 323
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 323 (sortPair 4 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 65) 4 0 2 3 54
      masks004 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[0]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index001 :
    HoloNaturalRow directData (54 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 54 1 1326 (sortPair 23 61) 1
  · change directData.holoMaps[54]!.pairNumbers[1]! = 1326
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1326 (sortPair 23 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 61) 2 2 4 1 54
      masks023 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[1]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index002 :
    HoloNaturalRow directData (54 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 54 2 1488 (sortPair 27 57) 1
  · change directData.holoMaps[54]!.pairNumbers[2]! = 1488
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1488 (sortPair 27 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 57) 6 2 0 1 54
      masks027 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[2]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index003 :
    HoloNaturalRow directData (54 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 54 3 1533 (sortPair 28 63) 1
  · change directData.holoMaps[54]!.pairNumbers[3]! = 1533
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1533 (sortPair 28 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 63) 6 6 0 5 54
      masks028 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[3]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index004 :
    HoloNaturalRow directData (54 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 54 4 1570 (sortPair 29 62) 1
  · change directData.holoMaps[54]!.pairNumbers[4]! = 1570
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1570 (sortPair 29 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 62) 2 6 4 5 54
      masks029 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[4]! = 1
    rw [holo_signs_code054]
    decide
  · exact Or.inl rfl

theorem holo_row_code054_index005 :
    HoloNaturalRow directData (54 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 54 5 1196 (sortPair 20 66) (-1)
  · change directData.holoMaps[54]!.pairNumbers[5]! = 1196
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1196 (sortPair 20 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 66) 6 0 0 3 54
      masks020 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[5]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_row_code054_index006 :
    HoloNaturalRow directData (54 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 54 6 1747 (sortPair 34 64) (-1)
  · change directData.holoMaps[54]!.pairNumbers[6]! = 1747
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1747 (sortPair 34 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 64) 4 2 2 1 54
      masks034 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[6]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_row_code054_index007 :
    HoloNaturalRow directData (54 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 54 7 2031 (sortPair 45 51) (-1)
  · change directData.holoMaps[54]!.pairNumbers[7]! = 2031
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 2031 (sortPair 45 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 51) 3 2 5 1 54
      masks045 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[7]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_row_code054_index008 :
    HoloNaturalRow directData (54 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 54 8 1941 (sortPair 41 55) (-1)
  · change directData.holoMaps[54]!.pairNumbers[8]! = 1941
    rw [holo_numbers_code054]
    decide
  · exact row_decode_of_list_query directData 1941 (sortPair 41 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 55) 5 0 3 3 54
      masks041 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[54]!.signs[8]! = (-1)
    rw [holo_signs_code054]
    decide
  · exact Or.inr rfl

theorem holo_rows_code054 :
    ∀ i : Fin ((holoCoordinates directData).gram 54).dimension,
      HoloRowSound directData (54 : Fin 256) i := by
  apply holo_rows_of_natural directData 54 9 holo_dimension_code054
  intro j
  fin_cases j
  · exact holo_row_code054_index000
  · exact holo_row_code054_index001
  · exact holo_row_code054_index002
  · exact holo_row_code054_index003
  · exact holo_row_code054_index004
  · exact holo_row_code054_index005
  · exact holo_row_code054_index006
  · exact holo_row_code054_index007
  · exact holo_row_code054_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code054_index000 :
    MixedNaturalRow directData (54 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 54 0 333 (4,65) 1
  · change directData.mixedMaps[54]!.pairNumbers[0]! = 333
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,65) 4 0 2 3 54
      masks004 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[0]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index001 :
    MixedNaturalRow directData (54 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 54 1 1602 (23,61) 1
  · change directData.mixedMaps[54]!.pairNumbers[1]! = 1602
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,61) 2 2 4 1 54
      masks023 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[1]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index002 :
    MixedNaturalRow directData (54 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 54 2 1866 (27,57) 1
  · change directData.mixedMaps[54]!.pairNumbers[2]! = 1866
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,57) 6 2 0 1 54
      masks027 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[2]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index003 :
    MixedNaturalRow directData (54 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 54 3 1939 (28,63) 1
  · change directData.mixedMaps[54]!.pairNumbers[3]! = 1939
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,63) 6 6 0 5 54
      masks028 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[3]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index004 :
    MixedNaturalRow directData (54 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 54 4 2005 (29,62) 1
  · change directData.mixedMaps[54]!.pairNumbers[4]! = 2005
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,62) 2 6 4 5 54
      masks029 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[4]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index005 :
    MixedNaturalRow directData (54 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 54 5 1406 (20,66) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[5]! = 1406
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,66) 6 0 0 3 54
      masks020 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[5]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index006 :
    MixedNaturalRow directData (54 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 54 6 2342 (34,64) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[6]! = 2342
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,64) 4 2 2 1 54
      masks034 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[6]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index007 :
    MixedNaturalRow directData (54 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 54 7 3846 (57,27) 1
  · change directData.mixedMaps[54]!.pairNumbers[7]! = 3846
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,27) 0 1 6 2 54
      masks057 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[7]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index008 :
    MixedNaturalRow directData (54 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 54 8 4110 (61,23) 1
  · change directData.mixedMaps[54]!.pairNumbers[8]! = 4110
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,23) 4 1 2 2 54
      masks061 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[8]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index009 :
    MixedNaturalRow directData (54 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 54 9 4183 (62,29) 1
  · change directData.mixedMaps[54]!.pairNumbers[9]! = 4183
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,29) 4 5 2 6 54
      masks062 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[9]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index010 :
    MixedNaturalRow directData (54 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 54 10 4249 (63,28) 1
  · change directData.mixedMaps[54]!.pairNumbers[10]! = 4249
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,28) 0 5 6 6 54
      masks063 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[10]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index011 :
    MixedNaturalRow directData (54 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 54 11 4359 (65,4) 1
  · change directData.mixedMaps[54]!.pairNumbers[11]! = 4359
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,4) 2 3 4 0 54
      masks065 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[11]! = 1
    rw [mixed_signs_code054]
    decide
  · exact Or.inl rfl

theorem mixed_row_code054_index012 :
    MixedNaturalRow directData (54 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 54 12 4322 (64,34) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[12]! = 4322
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,34) 2 1 4 2 54
      masks064 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[12]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index013 :
    MixedNaturalRow directData (54 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 54 13 4442 (66,20) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[13]! = 4442
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,20) 0 3 6 0 54
      masks066 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[13]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index014 :
    MixedNaturalRow directData (54 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 54 14 3462 (51,45) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[14]! = 3462
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,45) 5 1 3 2 54
      masks051 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[14]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index015 :
    MixedNaturalRow directData (54 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 54 15 3726 (55,41) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[15]! = 3726
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,41) 3 3 5 0 54
      masks055 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[15]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index016 :
    MixedNaturalRow directData (54 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 54 16 2802 (41,55) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[16]! = 2802
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,55) 5 0 3 3 54
      masks041 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[16]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_row_code054_index017 :
    MixedNaturalRow directData (54 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 54 17 3066 (45,51) (-1)
  · change directData.mixedMaps[54]!.pairNumbers[17]! = 3066
    rw [mixed_numbers_code054]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,51) 3 2 5 1 54
      masks045 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[54]!.signs[17]! = (-1)
    rw [mixed_signs_code054]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code054 :
    ∀ i : Fin ((mixedCoordinates directData).gram 54).dimension,
      MixedRowSound directData (54 : Fin 256) i := by
  apply mixed_rows_of_natural directData 54 18 mixed_dimension_code054
  intro j
  fin_cases j
  · exact mixed_row_code054_index000
  · exact mixed_row_code054_index001
  · exact mixed_row_code054_index002
  · exact mixed_row_code054_index003
  · exact mixed_row_code054_index004
  · exact mixed_row_code054_index005
  · exact mixed_row_code054_index006
  · exact mixed_row_code054_index007
  · exact mixed_row_code054_index008
  · exact mixed_row_code054_index009
  · exact mixed_row_code054_index010
  · exact mixed_row_code054_index011
  · exact mixed_row_code054_index012
  · exact mixed_row_code054_index013
  · exact mixed_row_code054_index014
  · exact mixed_row_code054_index015
  · exact mixed_row_code054_index016
  · exact mixed_row_code054_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
