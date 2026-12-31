/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/RowsPart05.holo_row_code071_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code071_index000 :
    HoloNaturalRow directData (71 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 71 0 544 (sortPair 8 44) 1
  · change directData.holoMaps[71]!.pairNumbers[0]! = 544
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 544 (sortPair 8 44) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 44) 4 4 3 0 71
      masks008 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[0]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index001 :
    HoloNaturalRow directData (71 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 71 1 978 (sortPair 16 42) 1
  · change directData.holoMaps[71]!.pairNumbers[1]! = 978
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 978 (sortPair 16 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 16 42) 2 0 5 4 71
      masks016 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[1]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index002 :
    HoloNaturalRow directData (71 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 71 2 1213 (sortPair 21 37) 1
  · change directData.holoMaps[71]!.pairNumbers[2]! = 1213
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1213 (sortPair 21 37) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 21 37) 6 4 1 0 71
      masks021 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[2]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index003 :
    HoloNaturalRow directData (71 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 71 3 1173 (sortPair 20 43) (-1)
  · change directData.holoMaps[71]!.pairNumbers[3]! = 1173
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1173 (sortPair 20 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 43) 6 0 1 4 71
      masks020 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[3]! = (-1)
    rw [holo_signs_code071]
    decide
  · exact Or.inr rfl

theorem holo_row_code071_index004 :
    HoloNaturalRow directData (71 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 71 4 1262 (sortPair 22 41) (-1)
  · change directData.holoMaps[71]!.pairNumbers[4]! = 1262
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1262 (sortPair 22 41) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 22 41) 2 4 5 0 71
      masks022 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[4]! = (-1)
    rw [holo_signs_code071]
    decide
  · exact Or.inr rfl

theorem holo_row_code071_index005 :
    HoloNaturalRow directData (71 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 71 5 1516 (sortPair 28 46) 1
  · change directData.holoMaps[71]!.pairNumbers[5]! = 1516
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1516 (sortPair 28 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 46) 6 6 1 2 71
      masks028 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[5]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index006 :
    HoloNaturalRow directData (71 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 71 6 1760 (sortPair 35 45) 1
  · change directData.holoMaps[71]!.pairNumbers[6]! = 1760
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 1760 (sortPair 35 45) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 45) 4 6 3 2 71
      masks035 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[6]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index007 :
    HoloNaturalRow directData (71 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 71 7 2170 (sortPair 52 64) 1
  · change directData.holoMaps[71]!.pairNumbers[7]! = 2170
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 2170 (sortPair 52 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 52 64) 5 5 2 1 71
      masks052 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[7]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_row_code071_index008 :
    HoloNaturalRow directData (71 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 71 8 2195 (sortPair 54 62) 1
  · change directData.holoMaps[71]!.pairNumbers[8]! = 2195
    rw [holo_numbers_code071]
    decide
  · exact row_decode_of_list_query directData 2195 (sortPair 54 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 54 62) 3 1 4 5 71
      masks054 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[71]!.signs[8]! = 1
    rw [holo_signs_code071]
    decide
  · exact Or.inl rfl

theorem holo_rows_code071 :
    ∀ i : Fin ((holoCoordinates directData).gram 71).dimension,
      HoloRowSound directData (71 : Fin 256) i := by
  apply holo_rows_of_natural directData 71 9 holo_dimension_code071
  intro j
  fin_cases j
  · exact holo_row_code071_index000
  · exact holo_row_code071_index001
  · exact holo_row_code071_index002
  · exact holo_row_code071_index003
  · exact holo_row_code071_index004
  · exact holo_row_code071_index005
  · exact holo_row_code071_index006
  · exact holo_row_code071_index007
  · exact holo_row_code071_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code071_index000 :
    MixedNaturalRow directData (71 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 71 0 580 (8,44) 1
  · change directData.mixedMaps[71]!.pairNumbers[0]! = 580
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,44) 4 4 3 0 71
      masks008 masks044 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[0]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index001 :
    MixedNaturalRow directData (71 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 71 1 1114 (16,42) 1
  · change directData.mixedMaps[71]!.pairNumbers[1]! = 1114
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,42) 2 0 5 4 71
      masks016 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[1]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index002 :
    MixedNaturalRow directData (71 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 71 2 1444 (21,37) 1
  · change directData.mixedMaps[71]!.pairNumbers[2]! = 1444
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,37) 6 4 1 0 71
      masks021 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[2]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index003 :
    MixedNaturalRow directData (71 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 71 3 1383 (20,43) (-1)
  · change directData.mixedMaps[71]!.pairNumbers[3]! = 1383
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,43) 6 0 1 4 71
      masks020 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[3]! = (-1)
    rw [mixed_signs_code071]
    decide
  · exact Or.inr rfl

theorem mixed_row_code071_index004 :
    MixedNaturalRow directData (71 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 71 4 1515 (22,41) (-1)
  · change directData.mixedMaps[71]!.pairNumbers[4]! = 1515
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,41) 2 4 5 0 71
      masks022 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[4]! = (-1)
    rw [mixed_signs_code071]
    decide
  · exact Or.inr rfl

theorem mixed_row_code071_index005 :
    MixedNaturalRow directData (71 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 71 5 1922 (28,46) 1
  · change directData.mixedMaps[71]!.pairNumbers[5]! = 1922
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,46) 6 6 1 2 71
      masks028 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[5]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index006 :
    MixedNaturalRow directData (71 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 71 6 2390 (35,45) 1
  · change directData.mixedMaps[71]!.pairNumbers[6]! = 2390
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,45) 4 6 3 2 71
      masks035 masks045 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[6]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index007 :
    MixedNaturalRow directData (71 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 71 7 2500 (37,21) 1
  · change directData.mixedMaps[71]!.pairNumbers[7]! = 2500
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,21) 1 0 6 4 71
      masks037 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[7]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index008 :
    MixedNaturalRow directData (71 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 71 8 2830 (42,16) 1
  · change directData.mixedMaps[71]!.pairNumbers[8]! = 2830
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,16) 5 4 2 0 71
      masks042 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[8]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index009 :
    MixedNaturalRow directData (71 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 71 9 2769 (41,22) (-1)
  · change directData.mixedMaps[71]!.pairNumbers[9]! = 2769
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,22) 5 0 2 4 71
      masks041 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[9]! = (-1)
    rw [mixed_signs_code071]
    decide
  · exact Or.inr rfl

theorem mixed_row_code071_index010 :
    MixedNaturalRow directData (71 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 71 10 2901 (43,20) (-1)
  · change directData.mixedMaps[71]!.pairNumbers[10]! = 2901
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,20) 1 4 6 0 71
      masks043 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[10]! = (-1)
    rw [mixed_signs_code071]
    decide
  · exact Or.inr rfl

theorem mixed_row_code071_index011 :
    MixedNaturalRow directData (71 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 71 11 2956 (44,8) 1
  · change directData.mixedMaps[71]!.pairNumbers[11]! = 2956
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (44,8) 3 0 4 4 71
      masks044 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[11]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index012 :
    MixedNaturalRow directData (71 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 71 12 3050 (45,35) 1
  · change directData.mixedMaps[71]!.pairNumbers[12]! = 3050
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (45,35) 3 2 4 6 71
      masks045 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[12]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index013 :
    MixedNaturalRow directData (71 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 71 13 3110 (46,28) 1
  · change directData.mixedMaps[71]!.pairNumbers[13]! = 3110
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,28) 1 2 6 6 71
      masks046 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[13]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index014 :
    MixedNaturalRow directData (71 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 71 14 3548 (52,64) 1
  · change directData.mixedMaps[71]!.pairNumbers[14]! = 3548
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,64) 5 5 2 1 71
      masks052 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[14]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index015 :
    MixedNaturalRow directData (71 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 71 15 3680 (54,62) 1
  · change directData.mixedMaps[71]!.pairNumbers[15]! = 3680
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (54,62) 3 1 4 5 71
      masks054 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[15]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index016 :
    MixedNaturalRow directData (71 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 71 16 4208 (62,54) 1
  · change directData.mixedMaps[71]!.pairNumbers[16]! = 4208
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,54) 4 5 3 1 71
      masks062 masks054 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[16]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_row_code071_index017 :
    MixedNaturalRow directData (71 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 71 17 4340 (64,52) 1
  · change directData.mixedMaps[71]!.pairNumbers[17]! = 4340
    rw [mixed_numbers_code071]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,52) 2 1 5 5 71
      masks064 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[71]!.signs[17]! = 1
    rw [mixed_signs_code071]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code071 :
    ∀ i : Fin ((mixedCoordinates directData).gram 71).dimension,
      MixedRowSound directData (71 : Fin 256) i := by
  apply mixed_rows_of_natural directData 71 18 mixed_dimension_code071
  intro j
  fin_cases j
  · exact mixed_row_code071_index000
  · exact mixed_row_code071_index001
  · exact mixed_row_code071_index002
  · exact mixed_row_code071_index003
  · exact mixed_row_code071_index004
  · exact mixed_row_code071_index005
  · exact mixed_row_code071_index006
  · exact mixed_row_code071_index007
  · exact mixed_row_code071_index008
  · exact mixed_row_code071_index009
  · exact mixed_row_code071_index010
  · exact mixed_row_code071_index011
  · exact mixed_row_code071_index012
  · exact mixed_row_code071_index013
  · exact mixed_row_code071_index014
  · exact mixed_row_code071_index015
  · exact mixed_row_code071_index016
  · exact mixed_row_code071_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
