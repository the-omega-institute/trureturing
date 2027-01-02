/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart05.holo_row_code039_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code039_index000 :
    HoloNaturalRow directData (39 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 39 0 303 (sortPair 4 45) 1
  · change directData.holoMaps[39]!.pairNumbers[0]! = 303
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 303 (sortPair 4 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 45) 4 0 3 2 39
      masks004 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[0]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index001 :
    HoloNaturalRow directData (39 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 39 1 1306 (sortPair 23 41) 1
  · change directData.holoMaps[39]!.pairNumbers[1]! = 1306
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1306 (sortPair 23 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 41) 2 2 5 0 39
      masks023 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[1]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index002 :
    HoloNaturalRow directData (39 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 39 2 1468 (sortPair 27 37) 1
  · change directData.holoMaps[39]!.pairNumbers[2]! = 1468
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1468 (sortPair 27 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 37) 6 2 1 0 39
      masks027 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[2]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index003 :
    HoloNaturalRow directData (39 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 39 3 1513 (sortPair 28 43) 1
  · change directData.holoMaps[39]!.pairNumbers[3]! = 1513
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1513 (sortPair 28 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 43) 6 6 1 4 39
      masks028 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[3]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index004 :
    HoloNaturalRow directData (39 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 39 4 1550 (sortPair 29 42) 1
  · change directData.holoMaps[39]!.pairNumbers[4]! = 1550
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1550 (sortPair 29 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 29 42) 2 6 5 4 39
      masks029 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[4]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index005 :
    HoloNaturalRow directData (39 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 39 5 1176 (sortPair 20 46) (-1)
  · change directData.holoMaps[39]!.pairNumbers[5]! = 1176
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1176 (sortPair 20 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 46) 6 0 1 2 39
      masks020 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[5]! = (-1)
    rw [holo_signs_code039]
    decide
  · exact Or.inr rfl

theorem holo_row_code039_index006 :
    HoloNaturalRow directData (39 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 39 6 1727 (sortPair 34 44) (-1)
  · change directData.holoMaps[39]!.pairNumbers[6]! = 1727
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 1727 (sortPair 34 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 44) 4 2 3 0 39
      masks034 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[6]! = (-1)
    rw [holo_signs_code039]
    decide
  · exact Or.inr rfl

theorem holo_row_code039_index007 :
    HoloNaturalRow directData (39 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 39 7 2156 (sortPair 51 65) 1
  · change directData.holoMaps[39]!.pairNumbers[7]! = 2156
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 2156 (sortPair 51 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 51 65) 5 1 2 3 39
      masks051 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[7]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_row_code039_index008 :
    HoloNaturalRow directData (39 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 39 8 2206 (sortPair 55 61) 1
  · change directData.holoMaps[39]!.pairNumbers[8]! = 2206
    rw [holo_numbers_code039]
    decide
  · exact row_decode_of_list_query directData 2206 (sortPair 55 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 61) 3 3 4 1 39
      masks055 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[39]!.signs[8]! = 1
    rw [holo_signs_code039]
    decide
  · exact Or.inl rfl

theorem holo_rows_code039 :
    ∀ i : Fin ((holoCoordinates directData).gram 39).dimension,
      HoloRowSound directData (39 : Fin 256) i := by
  apply holo_rows_of_natural directData 39 9 holo_dimension_code039
  intro j
  fin_cases j
  · exact holo_row_code039_index000
  · exact holo_row_code039_index001
  · exact holo_row_code039_index002
  · exact holo_row_code039_index003
  · exact holo_row_code039_index004
  · exact holo_row_code039_index005
  · exact holo_row_code039_index006
  · exact holo_row_code039_index007
  · exact holo_row_code039_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code039_index000 :
    MixedNaturalRow directData (39 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 39 0 313 (4,45) 1
  · change directData.mixedMaps[39]!.pairNumbers[0]! = 313
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,45) 4 0 3 2 39
      masks004 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[0]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index001 :
    MixedNaturalRow directData (39 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 39 1 1582 (23,41) 1
  · change directData.mixedMaps[39]!.pairNumbers[1]! = 1582
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,41) 2 2 5 0 39
      masks023 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[1]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index002 :
    MixedNaturalRow directData (39 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 39 2 1846 (27,37) 1
  · change directData.mixedMaps[39]!.pairNumbers[2]! = 1846
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,37) 6 2 1 0 39
      masks027 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[2]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index003 :
    MixedNaturalRow directData (39 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 39 3 1919 (28,43) 1
  · change directData.mixedMaps[39]!.pairNumbers[3]! = 1919
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,43) 6 6 1 4 39
      masks028 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[3]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index004 :
    MixedNaturalRow directData (39 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 39 4 1985 (29,42) 1
  · change directData.mixedMaps[39]!.pairNumbers[4]! = 1985
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,42) 2 6 5 4 39
      masks029 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[4]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index005 :
    MixedNaturalRow directData (39 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 39 5 1386 (20,46) (-1)
  · change directData.mixedMaps[39]!.pairNumbers[5]! = 1386
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,46) 6 0 1 2 39
      masks020 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[5]! = (-1)
    rw [mixed_signs_code039]
    decide
  · exact Or.inr rfl

theorem mixed_row_code039_index006 :
    MixedNaturalRow directData (39 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 39 6 2322 (34,44) (-1)
  · change directData.mixedMaps[39]!.pairNumbers[6]! = 2322
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,44) 4 2 3 0 39
      masks034 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[6]! = (-1)
    rw [mixed_signs_code039]
    decide
  · exact Or.inr rfl

theorem mixed_row_code039_index007 :
    MixedNaturalRow directData (39 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 39 7 2506 (37,27) 1
  · change directData.mixedMaps[39]!.pairNumbers[7]! = 2506
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,27) 1 0 6 2 39
      masks037 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[7]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index008 :
    MixedNaturalRow directData (39 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 39 8 2770 (41,23) 1
  · change directData.mixedMaps[39]!.pairNumbers[8]! = 2770
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,23) 5 0 2 2 39
      masks041 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[8]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index009 :
    MixedNaturalRow directData (39 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 39 9 2843 (42,29) 1
  · change directData.mixedMaps[39]!.pairNumbers[9]! = 2843
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,29) 5 4 2 6 39
      masks042 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[9]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index010 :
    MixedNaturalRow directData (39 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 39 10 2909 (43,28) 1
  · change directData.mixedMaps[39]!.pairNumbers[10]! = 2909
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,28) 1 4 6 6 39
      masks043 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[10]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index011 :
    MixedNaturalRow directData (39 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 39 11 3019 (45,4) 1
  · change directData.mixedMaps[39]!.pairNumbers[11]! = 3019
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,4) 3 2 4 0 39
      masks045 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[11]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index012 :
    MixedNaturalRow directData (39 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 39 12 2982 (44,34) (-1)
  · change directData.mixedMaps[39]!.pairNumbers[12]! = 2982
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,34) 3 0 4 2 39
      masks044 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[12]! = (-1)
    rw [mixed_signs_code039]
    decide
  · exact Or.inr rfl

theorem mixed_row_code039_index013 :
    MixedNaturalRow directData (39 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 39 13 3102 (46,20) (-1)
  · change directData.mixedMaps[39]!.pairNumbers[13]! = 3102
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,20) 1 2 6 0 39
      masks046 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[13]! = (-1)
    rw [mixed_signs_code039]
    decide
  · exact Or.inr rfl

theorem mixed_row_code039_index014 :
    MixedNaturalRow directData (39 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 39 14 3482 (51,65) 1
  · change directData.mixedMaps[39]!.pairNumbers[14]! = 3482
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,65) 5 1 2 3 39
      masks051 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[14]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index015 :
    MixedNaturalRow directData (39 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 39 15 3746 (55,61) 1
  · change directData.mixedMaps[39]!.pairNumbers[15]! = 3746
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,61) 3 3 4 1 39
      masks055 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[15]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index016 :
    MixedNaturalRow directData (39 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 39 16 4142 (61,55) 1
  · change directData.mixedMaps[39]!.pairNumbers[16]! = 4142
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,55) 4 1 3 3 39
      masks061 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[16]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_row_code039_index017 :
    MixedNaturalRow directData (39 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 39 17 4406 (65,51) 1
  · change directData.mixedMaps[39]!.pairNumbers[17]! = 4406
    rw [mixed_numbers_code039]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,51) 2 3 5 1 39
      masks065 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[39]!.signs[17]! = 1
    rw [mixed_signs_code039]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code039 :
    ∀ i : Fin ((mixedCoordinates directData).gram 39).dimension,
      MixedRowSound directData (39 : Fin 256) i := by
  apply mixed_rows_of_natural directData 39 18 mixed_dimension_code039
  intro j
  fin_cases j
  · exact mixed_row_code039_index000
  · exact mixed_row_code039_index001
  · exact mixed_row_code039_index002
  · exact mixed_row_code039_index003
  · exact mixed_row_code039_index004
  · exact mixed_row_code039_index005
  · exact mixed_row_code039_index006
  · exact mixed_row_code039_index007
  · exact mixed_row_code039_index008
  · exact mixed_row_code039_index009
  · exact mixed_row_code039_index010
  · exact mixed_row_code039_index011
  · exact mixed_row_code039_index012
  · exact mixed_row_code039_index013
  · exact mixed_row_code039_index014
  · exact mixed_row_code039_index015
  · exact mixed_row_code039_index016
  · exact mixed_row_code039_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
