/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart03
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart03.holo_row_code037_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code037_index000 :
    HoloNaturalRow directData (37 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 37 0 304 (sortPair 4 46) 1
  · change directData.holoMaps[37]!.pairNumbers[0]! = 304
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 304 (sortPair 4 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 46) 4 0 1 2 37
      masks004 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[0]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index001 :
    HoloNaturalRow directData (37 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 37 1 1586 (sortPair 30 41) 1
  · change directData.holoMaps[37]!.pairNumbers[1]! = 1586
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1586 (sortPair 30 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 41) 0 2 5 0 37
      masks030 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[1]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index002 :
    HoloNaturalRow directData (37 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 37 2 1720 (sortPair 34 37) 1
  · change directData.holoMaps[37]!.pairNumbers[2]! = 1720
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1720 (sortPair 34 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 37) 4 2 1 0 37
      masks034 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[2]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index003 :
    HoloNaturalRow directData (37 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 37 3 1758 (sortPair 35 43) 1
  · change directData.holoMaps[37]!.pairNumbers[3]! = 1758
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1758 (sortPair 35 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 43) 4 6 1 4 37
      masks035 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[3]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index004 :
    HoloNaturalRow directData (37 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 37 4 1788 (sortPair 36 42) 1
  · change directData.holoMaps[37]!.pairNumbers[4]! = 1788
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1788 (sortPair 36 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 42) 0 6 5 4 37
      masks036 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[4]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index005 :
    HoloNaturalRow directData (37 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 37 5 1475 (sortPair 27 44) (-1)
  · change directData.holoMaps[37]!.pairNumbers[5]! = 1475
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1475 (sortPair 27 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 44) 6 2 3 0 37
      masks027 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[5]! = (-1)
    rw [holo_signs_code037]
    decide
  · exact Or.inr rfl

theorem holo_row_code037_index006 :
    HoloNaturalRow directData (37 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 37 6 1175 (sortPair 20 45) (-1)
  · change directData.holoMaps[37]!.pairNumbers[6]! = 1175
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 1175 (sortPair 20 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 45) 6 0 3 2 37
      masks020 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[6]! = (-1)
    rw [holo_signs_code037]
    decide
  · exact Or.inr rfl

theorem holo_row_code037_index007 :
    HoloNaturalRow directData (37 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 37 7 2157 (sortPair 51 66) 1
  · change directData.holoMaps[37]!.pairNumbers[7]! = 2157
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 2157 (sortPair 51 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 66) 5 1 0 3 37
      masks051 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[7]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_row_code037_index008 :
    HoloNaturalRow directData (37 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 37 8 2217 (sortPair 56 61) 1
  · change directData.holoMaps[37]!.pairNumbers[8]! = 2217
    rw [holo_numbers_code037]
    decide
  · exact row_decode_of_list_query directData 2217 (sortPair 56 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 61) 1 3 4 1 37
      masks056 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[37]!.signs[8]! = 1
    rw [holo_signs_code037]
    decide
  · exact Or.inl rfl

theorem holo_rows_code037 :
    ∀ i : Fin ((holoCoordinates directData).gram 37).dimension,
      HoloRowSound directData (37 : Fin 256) i := by
  apply holo_rows_of_natural directData 37 9 holo_dimension_code037
  intro j
  fin_cases j
  · exact holo_row_code037_index000
  · exact holo_row_code037_index001
  · exact holo_row_code037_index002
  · exact holo_row_code037_index003
  · exact holo_row_code037_index004
  · exact holo_row_code037_index005
  · exact holo_row_code037_index006
  · exact holo_row_code037_index007
  · exact holo_row_code037_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code037_index000 :
    MixedNaturalRow directData (37 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 37 0 314 (4,46) 1
  · change directData.mixedMaps[37]!.pairNumbers[0]! = 314
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,46) 4 0 1 2 37
      masks004 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[0]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index001 :
    MixedNaturalRow directData (37 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 37 1 2051 (30,41) 1
  · change directData.mixedMaps[37]!.pairNumbers[1]! = 2051
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,41) 0 2 5 0 37
      masks030 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[1]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index002 :
    MixedNaturalRow directData (37 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 37 2 2315 (34,37) 1
  · change directData.mixedMaps[37]!.pairNumbers[2]! = 2315
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,37) 4 2 1 0 37
      masks034 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[2]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index003 :
    MixedNaturalRow directData (37 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 37 3 2388 (35,43) 1
  · change directData.mixedMaps[37]!.pairNumbers[3]! = 2388
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,43) 4 6 1 4 37
      masks035 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[3]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index004 :
    MixedNaturalRow directData (37 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 37 4 2454 (36,42) 1
  · change directData.mixedMaps[37]!.pairNumbers[4]! = 2454
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,42) 0 6 5 4 37
      masks036 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[4]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index005 :
    MixedNaturalRow directData (37 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 37 5 1853 (27,44) (-1)
  · change directData.mixedMaps[37]!.pairNumbers[5]! = 1853
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,44) 6 2 3 0 37
      masks027 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[5]! = (-1)
    rw [mixed_signs_code037]
    decide
  · exact Or.inr rfl

theorem mixed_row_code037_index006 :
    MixedNaturalRow directData (37 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 37 6 1385 (20,45) (-1)
  · change directData.mixedMaps[37]!.pairNumbers[6]! = 1385
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,45) 6 0 3 2 37
      masks020 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[6]! = (-1)
    rw [mixed_signs_code037]
    decide
  · exact Or.inr rfl

theorem mixed_row_code037_index007 :
    MixedNaturalRow directData (37 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 37 7 2513 (37,34) 1
  · change directData.mixedMaps[37]!.pairNumbers[7]! = 2513
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,34) 1 0 4 2 37
      masks037 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[7]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index008 :
    MixedNaturalRow directData (37 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 37 8 2777 (41,30) 1
  · change directData.mixedMaps[37]!.pairNumbers[8]! = 2777
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,30) 5 0 0 2 37
      masks041 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[8]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index009 :
    MixedNaturalRow directData (37 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 37 9 2850 (42,36) 1
  · change directData.mixedMaps[37]!.pairNumbers[9]! = 2850
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,36) 5 4 0 6 37
      masks042 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[9]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index010 :
    MixedNaturalRow directData (37 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 37 10 2916 (43,35) 1
  · change directData.mixedMaps[37]!.pairNumbers[10]! = 2916
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,35) 1 4 4 6 37
      masks043 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[10]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index011 :
    MixedNaturalRow directData (37 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 37 11 3086 (46,4) 1
  · change directData.mixedMaps[37]!.pairNumbers[11]! = 3086
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,4) 1 2 4 0 37
      masks046 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[11]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index012 :
    MixedNaturalRow directData (37 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 37 12 3035 (45,20) (-1)
  · change directData.mixedMaps[37]!.pairNumbers[12]! = 3035
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,20) 3 2 6 0 37
      masks045 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[12]! = (-1)
    rw [mixed_signs_code037]
    decide
  · exact Or.inr rfl

theorem mixed_row_code037_index013 :
    MixedNaturalRow directData (37 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 37 13 2975 (44,27) (-1)
  · change directData.mixedMaps[37]!.pairNumbers[13]! = 2975
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,27) 3 0 6 2 37
      masks044 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[13]! = (-1)
    rw [mixed_signs_code037]
    decide
  · exact Or.inr rfl

theorem mixed_row_code037_index014 :
    MixedNaturalRow directData (37 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 37 14 3483 (51,66) 1
  · change directData.mixedMaps[37]!.pairNumbers[14]! = 3483
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,66) 5 1 0 3 37
      masks051 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[14]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index015 :
    MixedNaturalRow directData (37 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 37 15 3813 (56,61) 1
  · change directData.mixedMaps[37]!.pairNumbers[15]! = 3813
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,61) 1 3 4 1 37
      masks056 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[15]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index016 :
    MixedNaturalRow directData (37 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 37 16 4143 (61,56) 1
  · change directData.mixedMaps[37]!.pairNumbers[16]! = 4143
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,56) 4 1 1 3 37
      masks061 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[16]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_row_code037_index017 :
    MixedNaturalRow directData (37 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 37 17 4473 (66,51) 1
  · change directData.mixedMaps[37]!.pairNumbers[17]! = 4473
    rw [mixed_numbers_code037]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,51) 0 3 5 1 37
      masks066 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[37]!.signs[17]! = 1
    rw [mixed_signs_code037]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code037 :
    ∀ i : Fin ((mixedCoordinates directData).gram 37).dimension,
      MixedRowSound directData (37 : Fin 256) i := by
  apply mixed_rows_of_natural directData 37 18 mixed_dimension_code037
  intro j
  fin_cases j
  · exact mixed_row_code037_index000
  · exact mixed_row_code037_index001
  · exact mixed_row_code037_index002
  · exact mixed_row_code037_index003
  · exact mixed_row_code037_index004
  · exact mixed_row_code037_index005
  · exact mixed_row_code037_index006
  · exact mixed_row_code037_index007
  · exact mixed_row_code037_index008
  · exact mixed_row_code037_index009
  · exact mixed_row_code037_index010
  · exact mixed_row_code037_index011
  · exact mixed_row_code037_index012
  · exact mixed_row_code037_index013
  · exact mixed_row_code037_index014
  · exact mixed_row_code037_index015
  · exact mixed_row_code037_index016
  · exact mixed_row_code037_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
