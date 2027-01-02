/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart14
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/RowsPart14.holo_row_code174_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code174_index000 :
    HoloNaturalRow directData (174 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 174 0 158 (sortPair 2 27) 1
  · change directData.holoMaps[174]!.pairNumbers[0]! = 158
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 158 (sortPair 2 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 2 27) 8 8 6 2 174
      masks002 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[0]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index001 :
    HoloNaturalRow directData (174 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 174 1 283 (sortPair 4 25) 1
  · change directData.holoMaps[174]!.pairNumbers[1]! = 283
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 283 (sortPair 4 25) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 25) 4 0 10 10 174
      masks004 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[1]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index002 :
    HoloNaturalRow directData (174 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 174 2 404 (sortPair 6 23) 1
  · change directData.holoMaps[174]!.pairNumbers[2]! = 404
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 404 (sortPair 6 23) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 23) 12 8 2 2 174
      masks006 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[2]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index003 :
    HoloNaturalRow directData (174 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 174 3 346 (sortPair 5 26) (-1)
  · change directData.holoMaps[174]!.pairNumbers[3]! = 346
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 346 (sortPair 5 26) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 26) 12 0 2 10 174
      masks005 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[3]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_row_code174_index004 :
    HoloNaturalRow directData (174 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 174 4 465 (sortPair 7 24) (-1)
  · change directData.holoMaps[174]!.pairNumbers[4]! = 465
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 465 (sortPair 7 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 24) 4 8 10 2 174
      masks007 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[4]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_row_code174_index005 :
    HoloNaturalRow directData (174 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 174 5 644 (sortPair 10 29) 1
  · change directData.holoMaps[174]!.pairNumbers[5]! = 644
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 644 (sortPair 10 29) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 29) 12 12 2 6 174
      masks010 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[5]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index006 :
    HoloNaturalRow directData (174 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 174 6 861 (sortPair 14 28) 1
  · change directData.holoMaps[174]!.pairNumbers[6]! = 861
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 861 (sortPair 14 28) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 14 28) 8 12 6 6 174
      masks014 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[6]! = 1
    rw [holo_signs_code174]
    decide
  · exact Or.inl rfl

theorem holo_row_code174_index007 :
    HoloNaturalRow directData (174 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 174 7 1069 (sortPair 18 34) (-1)
  · change directData.holoMaps[174]!.pairNumbers[7]! = 1069
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 1069 (sortPair 18 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 18 34) 10 8 4 2 174
      masks018 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[7]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_row_code174_index008 :
    HoloNaturalRow directData (174 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 174 8 1162 (sortPair 20 32) (-1)
  · change directData.holoMaps[174]!.pairNumbers[8]! = 1162
    rw [holo_numbers_code174]
    decide
  · exact row_decode_of_list_query directData 1162 (sortPair 20 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 32) 6 0 8 10 174
      masks020 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[174]!.signs[8]! = (-1)
    rw [holo_signs_code174]
    decide
  · exact Or.inr rfl

theorem holo_rows_code174 :
    ∀ i : Fin ((holoCoordinates directData).gram 174).dimension,
      HoloRowSound directData (174 : Fin 256) i := by
  apply holo_rows_of_natural directData 174 9 holo_dimension_code174
  intro j
  fin_cases j
  · exact holo_row_code174_index000
  · exact holo_row_code174_index001
  · exact holo_row_code174_index002
  · exact holo_row_code174_index003
  · exact holo_row_code174_index004
  · exact holo_row_code174_index005
  · exact holo_row_code174_index006
  · exact holo_row_code174_index007
  · exact holo_row_code174_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code174_index000 :
    MixedNaturalRow directData (174 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 174 0 161 (2,27) 1
  · change directData.mixedMaps[174]!.pairNumbers[0]! = 161
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (2,27) 8 8 6 2 174
      masks002 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[0]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index001 :
    MixedNaturalRow directData (174 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 174 1 293 (4,25) 1
  · change directData.mixedMaps[174]!.pairNumbers[1]! = 293
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,25) 4 0 10 10 174
      masks004 masks025 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[1]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index002 :
    MixedNaturalRow directData (174 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 174 2 425 (6,23) 1
  · change directData.mixedMaps[174]!.pairNumbers[2]! = 425
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,23) 12 8 2 2 174
      masks006 masks023 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[2]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index003 :
    MixedNaturalRow directData (174 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 174 3 361 (5,26) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[3]! = 361
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,26) 12 0 2 10 174
      masks005 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[3]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index004 :
    MixedNaturalRow directData (174 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 174 4 493 (7,24) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[4]! = 493
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,24) 4 8 10 2 174
      masks007 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[4]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index005 :
    MixedNaturalRow directData (174 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 174 5 699 (10,29) 1
  · change directData.mixedMaps[174]!.pairNumbers[5]! = 699
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,29) 12 12 2 6 174
      masks010 masks029 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[5]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index006 :
    MixedNaturalRow directData (174 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 174 6 966 (14,28) 1
  · change directData.mixedMaps[174]!.pairNumbers[6]! = 966
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (14,28) 8 12 6 6 174
      masks014 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[6]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index007 :
    MixedNaturalRow directData (174 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 174 7 1547 (23,6) 1
  · change directData.mixedMaps[174]!.pairNumbers[7]! = 1547
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (23,6) 2 2 12 8 174
      masks023 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[7]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index008 :
    MixedNaturalRow directData (174 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 174 8 1679 (25,4) 1
  · change directData.mixedMaps[174]!.pairNumbers[8]! = 1679
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (25,4) 10 10 4 0 174
      masks025 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[8]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index009 :
    MixedNaturalRow directData (174 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 174 9 1615 (24,7) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[9]! = 1615
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,7) 10 2 4 8 174
      masks024 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[9]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index010 :
    MixedNaturalRow directData (174 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 174 10 1747 (26,5) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[10]! = 1747
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,5) 2 10 12 0 174
      masks026 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[10]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index011 :
    MixedNaturalRow directData (174 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 174 11 1811 (27,2) 1
  · change directData.mixedMaps[174]!.pairNumbers[11]! = 1811
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,2) 6 2 8 8 174
      masks027 masks002 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[11]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index012 :
    MixedNaturalRow directData (174 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 174 12 1890 (28,14) 1
  · change directData.mixedMaps[174]!.pairNumbers[12]! = 1890
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,14) 6 6 8 12 174
      masks028 masks014 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[12]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index013 :
    MixedNaturalRow directData (174 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 174 13 1953 (29,10) 1
  · change directData.mixedMaps[174]!.pairNumbers[13]! = 1953
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (29,10) 2 6 12 12 174
      masks029 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[13]! = 1
    rw [mixed_signs_code174]
    decide
  · exact Or.inl rfl

theorem mixed_row_code174_index014 :
    MixedNaturalRow directData (174 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 174 14 1240 (18,34) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[14]! = 1240
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,34) 10 8 4 2 174
      masks018 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[14]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index015 :
    MixedNaturalRow directData (174 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 174 15 1372 (20,32) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[15]! = 1372
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,32) 6 0 8 10 174
      masks020 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[15]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index016 :
    MixedNaturalRow directData (174 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 174 16 2164 (32,20) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[16]! = 2164
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,20) 8 10 6 0 174
      masks032 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[16]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_row_code174_index017 :
    MixedNaturalRow directData (174 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 174 17 2296 (34,18) (-1)
  · change directData.mixedMaps[174]!.pairNumbers[17]! = 2296
    rw [mixed_numbers_code174]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,18) 4 2 10 8 174
      masks034 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[174]!.signs[17]! = (-1)
    rw [mixed_signs_code174]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code174 :
    ∀ i : Fin ((mixedCoordinates directData).gram 174).dimension,
      MixedRowSound directData (174 : Fin 256) i := by
  apply mixed_rows_of_natural directData 174 18 mixed_dimension_code174
  intro j
  fin_cases j
  · exact mixed_row_code174_index000
  · exact mixed_row_code174_index001
  · exact mixed_row_code174_index002
  · exact mixed_row_code174_index003
  · exact mixed_row_code174_index004
  · exact mixed_row_code174_index005
  · exact mixed_row_code174_index006
  · exact mixed_row_code174_index007
  · exact mixed_row_code174_index008
  · exact mixed_row_code174_index009
  · exact mixed_row_code174_index010
  · exact mixed_row_code174_index011
  · exact mixed_row_code174_index012
  · exact mixed_row_code174_index013
  · exact mixed_row_code174_index014
  · exact mixed_row_code174_index015
  · exact mixed_row_code174_index016
  · exact mixed_row_code174_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
