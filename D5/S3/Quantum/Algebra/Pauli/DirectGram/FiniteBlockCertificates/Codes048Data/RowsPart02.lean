/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/RowsPart02.holo_row_code050_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes048Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code050_index000 :
    HoloNaturalRow directData (50 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 50 0 65 (sortPair 0 65) 1
  · change directData.holoMaps[50]!.pairNumbers[0]! = 65
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 65 (sortPair 0 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 65) 0 0 2 3 50
      masks000 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[0]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index001 :
    HoloNaturalRow directData (50 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 50 1 1322 (sortPair 23 57) 1
  · change directData.holoMaps[50]!.pairNumbers[1]! = 1322
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1322 (sortPair 23 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 57) 2 2 0 1 50
      masks023 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[1]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index002 :
    HoloNaturalRow directData (50 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 50 2 1366 (sortPair 24 58) 1
  · change directData.holoMaps[50]!.pairNumbers[2]! = 1366
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1366 (sortPair 24 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 58) 10 2 8 1 50
      masks024 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[2]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index003 :
    HoloNaturalRow directData (50 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 50 3 1409 (sortPair 25 59) 1
  · change directData.holoMaps[50]!.pairNumbers[3]! = 1409
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1409 (sortPair 25 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 59) 10 10 8 9 50
      masks025 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[3]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index004 :
    HoloNaturalRow directData (50 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 50 4 1451 (sortPair 26 60) 1
  · change directData.holoMaps[50]!.pairNumbers[4]! = 1451
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1451 (sortPair 26 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 60) 2 10 0 9 50
      masks026 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[4]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index005 :
    HoloNaturalRow directData (50 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 50 5 1492 (sortPair 27 61) 1
  · change directData.holoMaps[50]!.pairNumbers[5]! = 1492
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1492 (sortPair 27 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 61) 6 2 4 1 50
      masks027 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[5]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index006 :
    HoloNaturalRow directData (50 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 50 6 1532 (sortPair 28 62) 1
  · change directData.holoMaps[50]!.pairNumbers[6]! = 1532
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1532 (sortPair 28 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 62) 6 6 4 5 50
      masks028 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[6]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index007 :
    HoloNaturalRow directData (50 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 50 7 1571 (sortPair 29 63) 1
  · change directData.holoMaps[50]!.pairNumbers[7]! = 1571
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1571 (sortPair 29 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 63) 2 6 0 5 50
      masks029 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[7]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index008 :
    HoloNaturalRow directData (50 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 50 8 1002 (sortPair 16 66) (-1)
  · change directData.holoMaps[50]!.pairNumbers[8]! = 1002
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1002 (sortPair 16 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 66) 2 0 0 3 50
      masks016 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[8]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index009 :
    HoloNaturalRow directData (50 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 50 9 1609 (sortPair 30 64) (-1)
  · change directData.holoMaps[50]!.pairNumbers[9]! = 1609
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1609 (sortPair 30 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 64) 0 2 2 1 50
      masks030 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[9]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index010 :
    HoloNaturalRow directData (50 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 50 10 2027 (sortPair 45 47) (-1)
  · change directData.holoMaps[50]!.pairNumbers[10]! = 2027
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 2027 (sortPair 45 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 45 47) 3 2 1 1 50
      masks045 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[10]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index011 :
    HoloNaturalRow directData (50 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 50 11 1831 (sortPair 37 55) (-1)
  · change directData.holoMaps[50]!.pairNumbers[11]! = 1831
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 1831 (sortPair 37 55) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 55) 1 0 3 3 50
      masks037 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[11]! = (-1)
    rw [holo_signs_code050]
    decide
  · exact Or.inr rfl

theorem holo_row_code050_index012 :
    HoloNaturalRow directData (50 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 50 12 2055 (sortPair 46 54) 1
  · change directData.holoMaps[50]!.pairNumbers[12]! = 2055
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 2055 (sortPair 46 54) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 46 54) 1 2 3 1 50
      masks046 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[12]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_row_code050_index013 :
    HoloNaturalRow directData (50 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 50 13 2014 (sortPair 44 56) 1
  · change directData.holoMaps[50]!.pairNumbers[13]! = 2014
    rw [holo_numbers_code050]
    decide
  · exact row_decode_of_list_query directData 2014 (sortPair 44 56) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 44 56) 3 0 1 3 50
      masks044 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[50]!.signs[13]! = 1
    rw [holo_signs_code050]
    decide
  · exact Or.inl rfl

theorem holo_rows_code050 :
    ∀ i : Fin ((holoCoordinates directData).gram 50).dimension,
      HoloRowSound directData (50 : Fin 256) i := by
  apply holo_rows_of_natural directData 50 14 holo_dimension_code050
  intro j
  fin_cases j
  · exact holo_row_code050_index000
  · exact holo_row_code050_index001
  · exact holo_row_code050_index002
  · exact holo_row_code050_index003
  · exact holo_row_code050_index004
  · exact holo_row_code050_index005
  · exact holo_row_code050_index006
  · exact holo_row_code050_index007
  · exact holo_row_code050_index008
  · exact holo_row_code050_index009
  · exact holo_row_code050_index010
  · exact holo_row_code050_index011
  · exact holo_row_code050_index012
  · exact holo_row_code050_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code050_index000 :
    MixedNaturalRow directData (50 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 50 0 65 (0,65) 1
  · change directData.mixedMaps[50]!.pairNumbers[0]! = 65
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,65) 0 0 2 3 50
      masks000 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[0]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index001 :
    MixedNaturalRow directData (50 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 50 1 1598 (23,57) 1
  · change directData.mixedMaps[50]!.pairNumbers[1]! = 1598
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,57) 2 2 0 1 50
      masks023 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[1]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index002 :
    MixedNaturalRow directData (50 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 50 2 1666 (24,58) 1
  · change directData.mixedMaps[50]!.pairNumbers[2]! = 1666
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,58) 10 2 8 1 50
      masks024 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[2]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index003 :
    MixedNaturalRow directData (50 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 50 3 1734 (25,59) 1
  · change directData.mixedMaps[50]!.pairNumbers[3]! = 1734
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,59) 10 10 8 9 50
      masks025 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[3]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index004 :
    MixedNaturalRow directData (50 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 50 4 1802 (26,60) 1
  · change directData.mixedMaps[50]!.pairNumbers[4]! = 1802
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,60) 2 10 0 9 50
      masks026 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[4]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index005 :
    MixedNaturalRow directData (50 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 50 5 1870 (27,61) 1
  · change directData.mixedMaps[50]!.pairNumbers[5]! = 1870
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,61) 6 2 4 1 50
      masks027 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[5]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index006 :
    MixedNaturalRow directData (50 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 50 6 1938 (28,62) 1
  · change directData.mixedMaps[50]!.pairNumbers[6]! = 1938
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,62) 6 6 4 5 50
      masks028 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[6]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index007 :
    MixedNaturalRow directData (50 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 50 7 2006 (29,63) 1
  · change directData.mixedMaps[50]!.pairNumbers[7]! = 2006
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,63) 2 6 0 5 50
      masks029 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[7]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index008 :
    MixedNaturalRow directData (50 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 50 8 1138 (16,66) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[8]! = 1138
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,66) 2 0 0 3 50
      masks016 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[8]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index009 :
    MixedNaturalRow directData (50 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 50 9 2074 (30,64) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[9]! = 2074
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,64) 0 2 2 1 50
      masks030 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[9]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index010 :
    MixedNaturalRow directData (50 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 50 10 3842 (57,23) 1
  · change directData.mixedMaps[50]!.pairNumbers[10]! = 3842
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,23) 0 1 2 2 50
      masks057 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[10]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index011 :
    MixedNaturalRow directData (50 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 50 11 3910 (58,24) 1
  · change directData.mixedMaps[50]!.pairNumbers[11]! = 3910
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,24) 8 1 10 2 50
      masks058 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[11]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index012 :
    MixedNaturalRow directData (50 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 50 12 3978 (59,25) 1
  · change directData.mixedMaps[50]!.pairNumbers[12]! = 3978
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,25) 8 9 10 10 50
      masks059 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[12]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index013 :
    MixedNaturalRow directData (50 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 50 13 4046 (60,26) 1
  · change directData.mixedMaps[50]!.pairNumbers[13]! = 4046
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,26) 0 9 2 10 50
      masks060 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[13]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index014 :
    MixedNaturalRow directData (50 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 50 14 4114 (61,27) 1
  · change directData.mixedMaps[50]!.pairNumbers[14]! = 4114
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,27) 4 1 6 2 50
      masks061 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[14]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index015 :
    MixedNaturalRow directData (50 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 50 15 4182 (62,28) 1
  · change directData.mixedMaps[50]!.pairNumbers[15]! = 4182
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,28) 4 5 6 6 50
      masks062 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[15]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index016 :
    MixedNaturalRow directData (50 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 50 16 4250 (63,29) 1
  · change directData.mixedMaps[50]!.pairNumbers[16]! = 4250
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,29) 0 5 2 6 50
      masks063 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[16]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index017 :
    MixedNaturalRow directData (50 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 50 17 4355 (65,0) 1
  · change directData.mixedMaps[50]!.pairNumbers[17]! = 4355
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,0) 2 3 0 0 50
      masks065 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[17]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index018 :
    MixedNaturalRow directData (50 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 50 18 4318 (64,30) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[18]! = 4318
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,30) 2 1 0 2 50
      masks064 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[18]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index019 :
    MixedNaturalRow directData (50 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 50 19 4438 (66,16) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[19]! = 4438
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,16) 0 3 2 0 50
      masks066 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[19]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index020 :
    MixedNaturalRow directData (50 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 50 20 3194 (47,45) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[20]! = 3194
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,45) 1 1 3 2 50
      masks047 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[20]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index021 :
    MixedNaturalRow directData (50 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 50 21 3722 (55,37) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[21]! = 3722
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,37) 3 3 1 0 50
      masks055 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[21]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index022 :
    MixedNaturalRow directData (50 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 50 22 3664 (54,46) 1
  · change directData.mixedMaps[50]!.pairNumbers[22]! = 3664
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,46) 3 1 1 2 50
      masks054 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[22]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index023 :
    MixedNaturalRow directData (50 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 50 23 3796 (56,44) 1
  · change directData.mixedMaps[50]!.pairNumbers[23]! = 3796
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,44) 1 3 3 0 50
      masks056 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[23]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index024 :
    MixedNaturalRow directData (50 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 50 24 2534 (37,55) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[24]! = 2534
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,55) 1 0 3 3 50
      masks037 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[24]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index025 :
    MixedNaturalRow directData (50 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 50 25 3062 (45,47) (-1)
  · change directData.mixedMaps[50]!.pairNumbers[25]! = 3062
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,47) 3 2 1 1 50
      masks045 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[25]! = (-1)
    rw [mixed_signs_code050]
    decide
  · exact Or.inr rfl

theorem mixed_row_code050_index026 :
    MixedNaturalRow directData (50 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 50 26 3004 (44,56) 1
  · change directData.mixedMaps[50]!.pairNumbers[26]! = 3004
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,56) 3 0 1 3 50
      masks044 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[26]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_row_code050_index027 :
    MixedNaturalRow directData (50 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 50 27 3136 (46,54) 1
  · change directData.mixedMaps[50]!.pairNumbers[27]! = 3136
    rw [mixed_numbers_code050]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,54) 1 2 3 1 50
      masks046 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[50]!.signs[27]! = 1
    rw [mixed_signs_code050]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code050 :
    ∀ i : Fin ((mixedCoordinates directData).gram 50).dimension,
      MixedRowSound directData (50 : Fin 256) i := by
  apply mixed_rows_of_natural directData 50 28 mixed_dimension_code050
  intro j
  fin_cases j
  · exact mixed_row_code050_index000
  · exact mixed_row_code050_index001
  · exact mixed_row_code050_index002
  · exact mixed_row_code050_index003
  · exact mixed_row_code050_index004
  · exact mixed_row_code050_index005
  · exact mixed_row_code050_index006
  · exact mixed_row_code050_index007
  · exact mixed_row_code050_index008
  · exact mixed_row_code050_index009
  · exact mixed_row_code050_index010
  · exact mixed_row_code050_index011
  · exact mixed_row_code050_index012
  · exact mixed_row_code050_index013
  · exact mixed_row_code050_index014
  · exact mixed_row_code050_index015
  · exact mixed_row_code050_index016
  · exact mixed_row_code050_index017
  · exact mixed_row_code050_index018
  · exact mixed_row_code050_index019
  · exact mixed_row_code050_index020
  · exact mixed_row_code050_index021
  · exact mixed_row_code050_index022
  · exact mixed_row_code050_index023
  · exact mixed_row_code050_index024
  · exact mixed_row_code050_index025
  · exact mixed_row_code050_index026
  · exact mixed_row_code050_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
