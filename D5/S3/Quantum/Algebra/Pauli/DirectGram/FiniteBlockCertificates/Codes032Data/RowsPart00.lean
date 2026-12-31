/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart00.holo_row_code033_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code033_index000 :
    HoloNaturalRow directData (33 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 33 0 46 (sortPair 0 46) 1
  · change directData.holoMaps[33]!.pairNumbers[0]! = 46
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 46 (sortPair 0 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 46) 0 0 1 2 33
      masks000 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[0]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index001 :
    HoloNaturalRow directData (33 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 33 1 1582 (sortPair 30 37) 1
  · change directData.holoMaps[33]!.pairNumbers[1]! = 1582
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1582 (sortPair 30 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 30 37) 0 2 1 0 33
      masks030 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[1]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index002 :
    HoloNaturalRow directData (33 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 33 2 1619 (sortPair 31 38) 1
  · change directData.holoMaps[33]!.pairNumbers[2]! = 1619
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1619 (sortPair 31 38) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 31 38) 8 2 9 0 33
      masks031 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[2]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index003 :
    HoloNaturalRow directData (33 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 33 3 1655 (sortPair 32 39) 1
  · change directData.holoMaps[33]!.pairNumbers[3]! = 1655
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1655 (sortPair 32 39) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 32 39) 8 10 9 8 33
      masks032 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[3]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index004 :
    HoloNaturalRow directData (33 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 33 4 1690 (sortPair 33 40) 1
  · change directData.holoMaps[33]!.pairNumbers[4]! = 1690
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1690 (sortPair 33 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 40) 0 10 1 8 33
      masks033 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[4]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index005 :
    HoloNaturalRow directData (33 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 33 5 1724 (sortPair 34 41) 1
  · change directData.holoMaps[33]!.pairNumbers[5]! = 1724
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1724 (sortPair 34 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 41) 4 2 5 0 33
      masks034 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[5]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index006 :
    HoloNaturalRow directData (33 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 33 6 1757 (sortPair 35 42) 1
  · change directData.holoMaps[33]!.pairNumbers[6]! = 1757
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1757 (sortPair 35 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 42) 4 6 5 4 33
      masks035 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[6]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index007 :
    HoloNaturalRow directData (33 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 33 7 1789 (sortPair 36 43) 1
  · change directData.holoMaps[33]!.pairNumbers[7]! = 1789
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1789 (sortPair 36 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 43) 0 6 1 4 33
      masks036 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[7]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index008 :
    HoloNaturalRow directData (33 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 33 8 1309 (sortPair 23 44) (-1)
  · change directData.holoMaps[33]!.pairNumbers[8]! = 1309
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 1309 (sortPair 23 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 23 44) 2 2 3 0 33
      masks023 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[8]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_row_code033_index009 :
    HoloNaturalRow directData (33 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 33 9 981 (sortPair 16 45) (-1)
  · change directData.holoMaps[33]!.pairNumbers[9]! = 981
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 981 (sortPair 16 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 45) 2 0 3 2 33
      masks016 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[9]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_row_code033_index010 :
    HoloNaturalRow directData (33 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 33 10 2087 (sortPair 47 66) 1
  · change directData.holoMaps[33]!.pairNumbers[10]! = 2087
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2087 (sortPair 47 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 47 66) 1 1 0 3 33
      masks047 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[10]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index011 :
    HoloNaturalRow directData (33 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 33 11 2213 (sortPair 56 57) 1
  · change directData.holoMaps[33]!.pairNumbers[11]! = 2213
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2213 (sortPair 56 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 56 57) 1 3 0 1 33
      masks056 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[11]! = 1
    rw [holo_signs_code033]
    decide
  · exact Or.inl rfl

theorem holo_row_code033_index012 :
    HoloNaturalRow directData (33 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 33 12 2209 (sortPair 55 64) (-1)
  · change directData.holoMaps[33]!.pairNumbers[12]! = 2209
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2209 (sortPair 55 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 55 64) 3 3 2 1 33
      masks055 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[12]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_row_code033_index013 :
    HoloNaturalRow directData (33 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 33 13 2198 (sortPair 54 65) (-1)
  · change directData.holoMaps[33]!.pairNumbers[13]! = 2198
    rw [holo_numbers_code033]
    decide
  · exact row_decode_of_list_query directData 2198 (sortPair 54 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 65) 3 1 2 3 33
      masks054 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[33]!.signs[13]! = (-1)
    rw [holo_signs_code033]
    decide
  · exact Or.inr rfl

theorem holo_rows_code033 :
    ∀ i : Fin ((holoCoordinates directData).gram 33).dimension,
      HoloRowSound directData (33 : Fin 256) i := by
  apply holo_rows_of_natural directData 33 14 holo_dimension_code033
  intro j
  fin_cases j
  · exact holo_row_code033_index000
  · exact holo_row_code033_index001
  · exact holo_row_code033_index002
  · exact holo_row_code033_index003
  · exact holo_row_code033_index004
  · exact holo_row_code033_index005
  · exact holo_row_code033_index006
  · exact holo_row_code033_index007
  · exact holo_row_code033_index008
  · exact holo_row_code033_index009
  · exact holo_row_code033_index010
  · exact holo_row_code033_index011
  · exact holo_row_code033_index012
  · exact holo_row_code033_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code033_index000 :
    MixedNaturalRow directData (33 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 33 0 46 (0,46) 1
  · change directData.mixedMaps[33]!.pairNumbers[0]! = 46
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,46) 0 0 1 2 33
      masks000 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[0]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index001 :
    MixedNaturalRow directData (33 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 33 1 2047 (30,37) 1
  · change directData.mixedMaps[33]!.pairNumbers[1]! = 2047
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,37) 0 2 1 0 33
      masks030 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[1]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index002 :
    MixedNaturalRow directData (33 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 33 2 2115 (31,38) 1
  · change directData.mixedMaps[33]!.pairNumbers[2]! = 2115
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,38) 8 2 9 0 33
      masks031 masks038 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[2]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index003 :
    MixedNaturalRow directData (33 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 33 3 2183 (32,39) 1
  · change directData.mixedMaps[33]!.pairNumbers[3]! = 2183
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,39) 8 10 9 8 33
      masks032 masks039 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[3]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index004 :
    MixedNaturalRow directData (33 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 33 4 2251 (33,40) 1
  · change directData.mixedMaps[33]!.pairNumbers[4]! = 2251
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,40) 0 10 1 8 33
      masks033 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[4]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index005 :
    MixedNaturalRow directData (33 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 33 5 2319 (34,41) 1
  · change directData.mixedMaps[33]!.pairNumbers[5]! = 2319
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,41) 4 2 5 0 33
      masks034 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[5]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index006 :
    MixedNaturalRow directData (33 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 33 6 2387 (35,42) 1
  · change directData.mixedMaps[33]!.pairNumbers[6]! = 2387
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,42) 4 6 5 4 33
      masks035 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[6]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index007 :
    MixedNaturalRow directData (33 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 33 7 2455 (36,43) 1
  · change directData.mixedMaps[33]!.pairNumbers[7]! = 2455
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,43) 0 6 1 4 33
      masks036 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[7]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index008 :
    MixedNaturalRow directData (33 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 33 8 1585 (23,44) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[8]! = 1585
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,44) 2 2 3 0 33
      masks023 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[8]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index009 :
    MixedNaturalRow directData (33 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 33 9 1117 (16,45) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[9]! = 1117
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,45) 2 0 3 2 33
      masks016 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[9]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index010 :
    MixedNaturalRow directData (33 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 33 10 2509 (37,30) 1
  · change directData.mixedMaps[33]!.pairNumbers[10]! = 2509
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,30) 1 0 0 2 33
      masks037 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[10]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index011 :
    MixedNaturalRow directData (33 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 33 11 2577 (38,31) 1
  · change directData.mixedMaps[33]!.pairNumbers[11]! = 2577
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (38,31) 9 0 8 2 33
      masks038 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[11]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index012 :
    MixedNaturalRow directData (33 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 33 12 2645 (39,32) 1
  · change directData.mixedMaps[33]!.pairNumbers[12]! = 2645
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (39,32) 9 8 8 10 33
      masks039 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[12]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index013 :
    MixedNaturalRow directData (33 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 33 13 2713 (40,33) 1
  · change directData.mixedMaps[33]!.pairNumbers[13]! = 2713
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,33) 1 8 0 10 33
      masks040 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[13]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index014 :
    MixedNaturalRow directData (33 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 33 14 2781 (41,34) 1
  · change directData.mixedMaps[33]!.pairNumbers[14]! = 2781
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,34) 5 0 4 2 33
      masks041 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[14]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index015 :
    MixedNaturalRow directData (33 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 33 15 2849 (42,35) 1
  · change directData.mixedMaps[33]!.pairNumbers[15]! = 2849
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,35) 5 4 4 6 33
      masks042 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[15]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index016 :
    MixedNaturalRow directData (33 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 33 16 2917 (43,36) 1
  · change directData.mixedMaps[33]!.pairNumbers[16]! = 2917
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,36) 1 4 0 6 33
      masks043 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[16]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index017 :
    MixedNaturalRow directData (33 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 33 17 3082 (46,0) 1
  · change directData.mixedMaps[33]!.pairNumbers[17]! = 3082
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,0) 1 2 0 0 33
      masks046 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[17]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index018 :
    MixedNaturalRow directData (33 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 33 18 3031 (45,16) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[18]! = 3031
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,16) 3 2 2 0 33
      masks045 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[18]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index019 :
    MixedNaturalRow directData (33 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 33 19 2971 (44,23) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[19]! = 2971
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,23) 3 0 2 2 33
      masks044 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[19]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index020 :
    MixedNaturalRow directData (33 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 33 20 3215 (47,66) 1
  · change directData.mixedMaps[33]!.pairNumbers[20]! = 3215
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,66) 1 1 0 3 33
      masks047 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[20]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index021 :
    MixedNaturalRow directData (33 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 33 21 3809 (56,57) 1
  · change directData.mixedMaps[33]!.pairNumbers[21]! = 3809
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (56,57) 1 3 0 1 33
      masks056 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[21]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index022 :
    MixedNaturalRow directData (33 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 33 22 3749 (55,64) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[22]! = 3749
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (55,64) 3 3 2 1 33
      masks055 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[22]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index023 :
    MixedNaturalRow directData (33 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 33 23 3683 (54,65) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[23]! = 3683
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,65) 3 1 2 3 33
      masks054 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[23]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index024 :
    MixedNaturalRow directData (33 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 33 24 3875 (57,56) 1
  · change directData.mixedMaps[33]!.pairNumbers[24]! = 3875
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,56) 0 1 1 3 33
      masks057 masks056 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[24]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index025 :
    MixedNaturalRow directData (33 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 33 25 4469 (66,47) 1
  · change directData.mixedMaps[33]!.pairNumbers[25]! = 4469
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,47) 0 3 1 1 33
      masks066 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[25]! = 1
    rw [mixed_signs_code033]
    decide
  · exact Or.inl rfl

theorem mixed_row_code033_index026 :
    MixedNaturalRow directData (33 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 33 26 4409 (65,54) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[26]! = 4409
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,54) 2 3 3 1 33
      masks065 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[26]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_row_code033_index027 :
    MixedNaturalRow directData (33 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 33 27 4343 (64,55) (-1)
  · change directData.mixedMaps[33]!.pairNumbers[27]! = 4343
    rw [mixed_numbers_code033]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,55) 2 1 3 3 33
      masks064 masks055 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[33]!.signs[27]! = (-1)
    rw [mixed_signs_code033]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code033 :
    ∀ i : Fin ((mixedCoordinates directData).gram 33).dimension,
      MixedRowSound directData (33 : Fin 256) i := by
  apply mixed_rows_of_natural directData 33 28 mixed_dimension_code033
  intro j
  fin_cases j
  · exact mixed_row_code033_index000
  · exact mixed_row_code033_index001
  · exact mixed_row_code033_index002
  · exact mixed_row_code033_index003
  · exact mixed_row_code033_index004
  · exact mixed_row_code033_index005
  · exact mixed_row_code033_index006
  · exact mixed_row_code033_index007
  · exact mixed_row_code033_index008
  · exact mixed_row_code033_index009
  · exact mixed_row_code033_index010
  · exact mixed_row_code033_index011
  · exact mixed_row_code033_index012
  · exact mixed_row_code033_index013
  · exact mixed_row_code033_index014
  · exact mixed_row_code033_index015
  · exact mixed_row_code033_index016
  · exact mixed_row_code033_index017
  · exact mixed_row_code033_index018
  · exact mixed_row_code033_index019
  · exact mixed_row_code033_index020
  · exact mixed_row_code033_index021
  · exact mixed_row_code033_index022
  · exact mixed_row_code033_index023
  · exact mixed_row_code033_index024
  · exact mixed_row_code033_index025
  · exact mixed_row_code033_index026
  · exact mixed_row_code033_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
