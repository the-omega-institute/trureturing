/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart01.holo_row_code035_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code035_index000 :
    HoloNaturalRow directData (35 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 35 0 45 (sortPair 0 45) 1
  · change directData.holoMaps[35]!.pairNumbers[0]! = 45
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 45 (sortPair 0 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 45) 0 0 3 2 35
      masks000 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[0]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index001 :
    HoloNaturalRow directData (35 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 35 1 1302 (sortPair 23 37) 1
  · change directData.holoMaps[35]!.pairNumbers[1]! = 1302
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1302 (sortPair 23 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 37) 2 2 1 0 35
      masks023 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[1]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index002 :
    HoloNaturalRow directData (35 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 35 2 1346 (sortPair 24 38) 1
  · change directData.holoMaps[35]!.pairNumbers[2]! = 1346
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1346 (sortPair 24 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 24 38) 10 2 9 0 35
      masks024 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[2]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index003 :
    HoloNaturalRow directData (35 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 35 3 1389 (sortPair 25 39) 1
  · change directData.holoMaps[35]!.pairNumbers[3]! = 1389
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1389 (sortPair 25 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 25 39) 10 10 9 8 35
      masks025 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[3]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index004 :
    HoloNaturalRow directData (35 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 35 4 1431 (sortPair 26 40) 1
  · change directData.holoMaps[35]!.pairNumbers[4]! = 1431
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1431 (sortPair 26 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 40) 2 10 1 8 35
      masks026 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[4]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index005 :
    HoloNaturalRow directData (35 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 35 5 1472 (sortPair 27 41) 1
  · change directData.holoMaps[35]!.pairNumbers[5]! = 1472
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1472 (sortPair 27 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 41) 6 2 5 0 35
      masks027 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[5]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index006 :
    HoloNaturalRow directData (35 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 35 6 1512 (sortPair 28 42) 1
  · change directData.holoMaps[35]!.pairNumbers[6]! = 1512
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1512 (sortPair 28 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 42) 6 6 5 4 35
      masks028 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[6]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index007 :
    HoloNaturalRow directData (35 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 35 7 1551 (sortPair 29 43) 1
  · change directData.holoMaps[35]!.pairNumbers[7]! = 1551
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1551 (sortPair 29 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 43) 2 6 1 4 35
      masks029 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[7]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index008 :
    HoloNaturalRow directData (35 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 35 8 982 (sortPair 16 46) (-1)
  · change directData.holoMaps[35]!.pairNumbers[8]! = 982
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 982 (sortPair 16 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 46) 2 0 1 2 35
      masks016 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[8]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_row_code035_index009 :
    HoloNaturalRow directData (35 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 35 9 1589 (sortPair 30 44) (-1)
  · change directData.holoMaps[35]!.pairNumbers[9]! = 1589
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 1589 (sortPair 30 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 44) 0 2 3 0 35
      masks030 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[9]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_row_code035_index010 :
    HoloNaturalRow directData (35 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 35 10 2086 (sortPair 47 65) 1
  · change directData.holoMaps[35]!.pairNumbers[10]! = 2086
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2086 (sortPair 47 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 65) 1 1 2 3 35
      masks047 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[10]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index011 :
    HoloNaturalRow directData (35 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 35 11 2202 (sortPair 55 57) 1
  · change directData.holoMaps[35]!.pairNumbers[11]! = 2202
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2202 (sortPair 55 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 57) 3 3 0 1 35
      masks055 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[11]! = 1
    rw [holo_signs_code035]
    decide
  · exact Or.inl rfl

theorem holo_row_code035_index012 :
    HoloNaturalRow directData (35 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 35 12 2199 (sortPair 54 66) (-1)
  · change directData.holoMaps[35]!.pairNumbers[12]! = 2199
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2199 (sortPair 54 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 66) 3 1 0 3 35
      masks054 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[12]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_row_code035_index013 :
    HoloNaturalRow directData (35 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 35 13 2220 (sortPair 56 64) (-1)
  · change directData.holoMaps[35]!.pairNumbers[13]! = 2220
    rw [holo_numbers_code035]
    decide
  · exact row_decode_of_list_query directData 2220 (sortPair 56 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 64) 1 3 2 1 35
      masks056 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[35]!.signs[13]! = (-1)
    rw [holo_signs_code035]
    decide
  · exact Or.inr rfl

theorem holo_rows_code035 :
    ∀ i : Fin ((holoCoordinates directData).gram 35).dimension,
      HoloRowSound directData (35 : Fin 256) i := by
  apply holo_rows_of_natural directData 35 14 holo_dimension_code035
  intro j
  fin_cases j
  · exact holo_row_code035_index000
  · exact holo_row_code035_index001
  · exact holo_row_code035_index002
  · exact holo_row_code035_index003
  · exact holo_row_code035_index004
  · exact holo_row_code035_index005
  · exact holo_row_code035_index006
  · exact holo_row_code035_index007
  · exact holo_row_code035_index008
  · exact holo_row_code035_index009
  · exact holo_row_code035_index010
  · exact holo_row_code035_index011
  · exact holo_row_code035_index012
  · exact holo_row_code035_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code035_index000 :
    MixedNaturalRow directData (35 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 35 0 45 (0,45) 1
  · change directData.mixedMaps[35]!.pairNumbers[0]! = 45
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,45) 0 0 3 2 35
      masks000 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[0]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index001 :
    MixedNaturalRow directData (35 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 35 1 1578 (23,37) 1
  · change directData.mixedMaps[35]!.pairNumbers[1]! = 1578
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,37) 2 2 1 0 35
      masks023 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[1]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index002 :
    MixedNaturalRow directData (35 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 35 2 1646 (24,38) 1
  · change directData.mixedMaps[35]!.pairNumbers[2]! = 1646
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,38) 10 2 9 0 35
      masks024 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[2]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index003 :
    MixedNaturalRow directData (35 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 35 3 1714 (25,39) 1
  · change directData.mixedMaps[35]!.pairNumbers[3]! = 1714
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,39) 10 10 9 8 35
      masks025 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[3]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index004 :
    MixedNaturalRow directData (35 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 35 4 1782 (26,40) 1
  · change directData.mixedMaps[35]!.pairNumbers[4]! = 1782
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,40) 2 10 1 8 35
      masks026 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[4]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index005 :
    MixedNaturalRow directData (35 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 35 5 1850 (27,41) 1
  · change directData.mixedMaps[35]!.pairNumbers[5]! = 1850
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,41) 6 2 5 0 35
      masks027 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[5]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index006 :
    MixedNaturalRow directData (35 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 35 6 1918 (28,42) 1
  · change directData.mixedMaps[35]!.pairNumbers[6]! = 1918
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,42) 6 6 5 4 35
      masks028 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[6]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index007 :
    MixedNaturalRow directData (35 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 35 7 1986 (29,43) 1
  · change directData.mixedMaps[35]!.pairNumbers[7]! = 1986
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,43) 2 6 1 4 35
      masks029 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[7]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index008 :
    MixedNaturalRow directData (35 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 35 8 1118 (16,46) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[8]! = 1118
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,46) 2 0 1 2 35
      masks016 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[8]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index009 :
    MixedNaturalRow directData (35 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 35 9 2054 (30,44) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[9]! = 2054
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,44) 0 2 3 0 35
      masks030 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[9]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index010 :
    MixedNaturalRow directData (35 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 35 10 2502 (37,23) 1
  · change directData.mixedMaps[35]!.pairNumbers[10]! = 2502
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,23) 1 0 2 2 35
      masks037 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[10]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index011 :
    MixedNaturalRow directData (35 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 35 11 2570 (38,24) 1
  · change directData.mixedMaps[35]!.pairNumbers[11]! = 2570
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,24) 9 0 10 2 35
      masks038 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[11]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index012 :
    MixedNaturalRow directData (35 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 35 12 2638 (39,25) 1
  · change directData.mixedMaps[35]!.pairNumbers[12]! = 2638
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,25) 9 8 10 10 35
      masks039 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[12]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index013 :
    MixedNaturalRow directData (35 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 35 13 2706 (40,26) 1
  · change directData.mixedMaps[35]!.pairNumbers[13]! = 2706
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,26) 1 8 2 10 35
      masks040 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[13]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index014 :
    MixedNaturalRow directData (35 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 35 14 2774 (41,27) 1
  · change directData.mixedMaps[35]!.pairNumbers[14]! = 2774
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,27) 5 0 6 2 35
      masks041 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[14]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index015 :
    MixedNaturalRow directData (35 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 35 15 2842 (42,28) 1
  · change directData.mixedMaps[35]!.pairNumbers[15]! = 2842
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,28) 5 4 6 6 35
      masks042 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[15]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index016 :
    MixedNaturalRow directData (35 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 35 16 2910 (43,29) 1
  · change directData.mixedMaps[35]!.pairNumbers[16]! = 2910
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,29) 1 4 2 6 35
      masks043 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[16]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index017 :
    MixedNaturalRow directData (35 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 35 17 3015 (45,0) 1
  · change directData.mixedMaps[35]!.pairNumbers[17]! = 3015
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,0) 3 2 0 0 35
      masks045 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[17]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index018 :
    MixedNaturalRow directData (35 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 35 18 2978 (44,30) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[18]! = 2978
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,30) 3 0 0 2 35
      masks044 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[18]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index019 :
    MixedNaturalRow directData (35 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 35 19 3098 (46,16) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[19]! = 3098
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,16) 1 2 2 0 35
      masks046 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[19]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index020 :
    MixedNaturalRow directData (35 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 35 20 3214 (47,65) 1
  · change directData.mixedMaps[35]!.pairNumbers[20]! = 3214
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,65) 1 1 2 3 35
      masks047 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[20]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index021 :
    MixedNaturalRow directData (35 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 35 21 3742 (55,57) 1
  · change directData.mixedMaps[35]!.pairNumbers[21]! = 3742
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,57) 3 3 0 1 35
      masks055 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[21]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index022 :
    MixedNaturalRow directData (35 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 35 22 3684 (54,66) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[22]! = 3684
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,66) 3 1 0 3 35
      masks054 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[22]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index023 :
    MixedNaturalRow directData (35 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 35 23 3816 (56,64) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[23]! = 3816
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,64) 1 3 2 1 35
      masks056 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[23]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index024 :
    MixedNaturalRow directData (35 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 35 24 3874 (57,55) 1
  · change directData.mixedMaps[35]!.pairNumbers[24]! = 3874
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,55) 0 1 3 3 35
      masks057 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[24]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index025 :
    MixedNaturalRow directData (35 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 35 25 4402 (65,47) 1
  · change directData.mixedMaps[35]!.pairNumbers[25]! = 4402
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,47) 2 3 1 1 35
      masks065 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[25]! = 1
    rw [mixed_signs_code035]
    decide
  · exact Or.inl rfl

theorem mixed_row_code035_index026 :
    MixedNaturalRow directData (35 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 35 26 4344 (64,56) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[26]! = 4344
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,56) 2 1 1 3 35
      masks064 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[26]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_row_code035_index027 :
    MixedNaturalRow directData (35 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 35 27 4476 (66,54) (-1)
  · change directData.mixedMaps[35]!.pairNumbers[27]! = 4476
    rw [mixed_numbers_code035]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,54) 0 3 3 1 35
      masks066 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[35]!.signs[27]! = (-1)
    rw [mixed_signs_code035]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code035 :
    ∀ i : Fin ((mixedCoordinates directData).gram 35).dimension,
      MixedRowSound directData (35 : Fin 256) i := by
  apply mixed_rows_of_natural directData 35 28 mixed_dimension_code035
  intro j
  fin_cases j
  · exact mixed_row_code035_index000
  · exact mixed_row_code035_index001
  · exact mixed_row_code035_index002
  · exact mixed_row_code035_index003
  · exact mixed_row_code035_index004
  · exact mixed_row_code035_index005
  · exact mixed_row_code035_index006
  · exact mixed_row_code035_index007
  · exact mixed_row_code035_index008
  · exact mixed_row_code035_index009
  · exact mixed_row_code035_index010
  · exact mixed_row_code035_index011
  · exact mixed_row_code035_index012
  · exact mixed_row_code035_index013
  · exact mixed_row_code035_index014
  · exact mixed_row_code035_index015
  · exact mixed_row_code035_index016
  · exact mixed_row_code035_index017
  · exact mixed_row_code035_index018
  · exact mixed_row_code035_index019
  · exact mixed_row_code035_index020
  · exact mixed_row_code035_index021
  · exact mixed_row_code035_index022
  · exact mixed_row_code035_index023
  · exact mixed_row_code035_index024
  · exact mixed_row_code035_index025
  · exact mixed_row_code035_index026
  · exact mixed_row_code035_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
