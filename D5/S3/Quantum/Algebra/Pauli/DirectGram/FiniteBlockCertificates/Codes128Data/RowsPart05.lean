/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/RowsPart05.holo_row_code134_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes128Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code134_index000 :
    HoloNaturalRow directData (134 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 134 0 215 (sortPair 3 20) 1
  · change directData.holoMaps[134]!.pairNumbers[0]! = 215
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 215 (sortPair 3 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 20) 0 8 6 0 134
      masks003 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[0]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index001 :
    HoloNaturalRow directData (134 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 134 1 277 (sortPair 4 19) 1
  · change directData.holoMaps[134]!.pairNumbers[1]! = 277
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 277 (sortPair 4 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 19) 4 0 2 8 134
      masks004 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[1]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index002 :
    HoloNaturalRow directData (134 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 134 2 457 (sortPair 7 16) 1
  · change directData.holoMaps[134]!.pairNumbers[2]! = 457
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 457 (sortPair 7 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 16) 4 8 2 0 134
      masks007 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[2]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index003 :
    HoloNaturalRow directData (134 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 134 3 398 (sortPair 6 17) (-1)
  · change directData.holoMaps[134]!.pairNumbers[3]! = 398
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 398 (sortPair 6 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 17) 12 8 10 0 134
      masks006 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[3]! = (-1)
    rw [holo_signs_code134]
    decide
  · exact Or.inr rfl

theorem holo_row_code134_index004 :
    HoloNaturalRow directData (134 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 134 4 338 (sortPair 5 18) (-1)
  · change directData.holoMaps[134]!.pairNumbers[4]! = 338
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 338 (sortPair 5 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 18) 12 0 10 8 134
      masks005 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[4]! = (-1)
    rw [holo_signs_code134]
    decide
  · exact Or.inr rfl

theorem holo_row_code134_index005 :
    HoloNaturalRow directData (134 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 134 5 693 (sortPair 11 22) 1
  · change directData.holoMaps[134]!.pairNumbers[5]! = 693
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 693 (sortPair 11 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 22) 4 12 2 4 134
      masks011 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[5]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index006 :
    HoloNaturalRow directData (134 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 134 6 906 (sortPair 15 21) 1
  · change directData.holoMaps[134]!.pairNumbers[6]! = 906
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 906 (sortPair 15 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 21) 0 12 6 4 134
      masks015 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[6]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index007 :
    HoloNaturalRow directData (134 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 134 7 1425 (sortPair 26 34) 1
  · change directData.holoMaps[134]!.pairNumbers[7]! = 1425
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 1425 (sortPair 26 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 34) 2 10 4 2 134
      masks026 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[7]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_row_code134_index008 :
    HoloNaturalRow directData (134 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 134 8 1464 (sortPair 27 33) 1
  · change directData.holoMaps[134]!.pairNumbers[8]! = 1464
    rw [holo_numbers_code134]
    decide
  · exact row_decode_of_list_query directData 1464 (sortPair 27 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 33) 6 2 0 10 134
      masks027 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[134]!.signs[8]! = 1
    rw [holo_signs_code134]
    decide
  · exact Or.inl rfl

theorem holo_rows_code134 :
    ∀ i : Fin ((holoCoordinates directData).gram 134).dimension,
      HoloRowSound directData (134 : Fin 256) i := by
  apply holo_rows_of_natural directData 134 9 holo_dimension_code134
  intro j
  fin_cases j
  · exact holo_row_code134_index000
  · exact holo_row_code134_index001
  · exact holo_row_code134_index002
  · exact holo_row_code134_index003
  · exact holo_row_code134_index004
  · exact holo_row_code134_index005
  · exact holo_row_code134_index006
  · exact holo_row_code134_index007
  · exact holo_row_code134_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code134_index000 :
    MixedNaturalRow directData (134 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 134 0 221 (3,20) 1
  · change directData.mixedMaps[134]!.pairNumbers[0]! = 221
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,20) 0 8 6 0 134
      masks003 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[0]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index001 :
    MixedNaturalRow directData (134 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 134 1 287 (4,19) 1
  · change directData.mixedMaps[134]!.pairNumbers[1]! = 287
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,19) 4 0 2 8 134
      masks004 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[1]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index002 :
    MixedNaturalRow directData (134 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 134 2 485 (7,16) 1
  · change directData.mixedMaps[134]!.pairNumbers[2]! = 485
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,16) 4 8 2 0 134
      masks007 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[2]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index003 :
    MixedNaturalRow directData (134 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 134 3 419 (6,17) (-1)
  · change directData.mixedMaps[134]!.pairNumbers[3]! = 419
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,17) 12 8 10 0 134
      masks006 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[3]! = (-1)
    rw [mixed_signs_code134]
    decide
  · exact Or.inr rfl

theorem mixed_row_code134_index004 :
    MixedNaturalRow directData (134 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 134 4 353 (5,18) (-1)
  · change directData.mixedMaps[134]!.pairNumbers[4]! = 353
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,18) 12 0 10 8 134
      masks005 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[4]! = (-1)
    rw [mixed_signs_code134]
    decide
  · exact Or.inr rfl

theorem mixed_row_code134_index005 :
    MixedNaturalRow directData (134 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 134 5 759 (11,22) 1
  · change directData.mixedMaps[134]!.pairNumbers[5]! = 759
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,22) 4 12 2 4 134
      masks011 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[5]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index006 :
    MixedNaturalRow directData (134 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 134 6 1026 (15,21) 1
  · change directData.mixedMaps[134]!.pairNumbers[6]! = 1026
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,21) 0 12 6 4 134
      masks015 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[6]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index007 :
    MixedNaturalRow directData (134 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 134 7 1079 (16,7) 1
  · change directData.mixedMaps[134]!.pairNumbers[7]! = 1079
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,7) 2 0 4 8 134
      masks016 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[7]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index008 :
    MixedNaturalRow directData (134 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 134 8 1277 (19,4) 1
  · change directData.mixedMaps[134]!.pairNumbers[8]! = 1277
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,4) 2 8 4 0 134
      masks019 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[8]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index009 :
    MixedNaturalRow directData (134 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 134 9 1211 (18,5) (-1)
  · change directData.mixedMaps[134]!.pairNumbers[9]! = 1211
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,5) 10 8 12 0 134
      masks018 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[9]! = (-1)
    rw [mixed_signs_code134]
    decide
  · exact Or.inr rfl

theorem mixed_row_code134_index010 :
    MixedNaturalRow directData (134 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 134 10 1145 (17,6) (-1)
  · change directData.mixedMaps[134]!.pairNumbers[10]! = 1145
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,6) 10 0 12 8 134
      masks017 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[10]! = (-1)
    rw [mixed_signs_code134]
    decide
  · exact Or.inr rfl

theorem mixed_row_code134_index011 :
    MixedNaturalRow directData (134 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 134 11 1343 (20,3) 1
  · change directData.mixedMaps[134]!.pairNumbers[11]! = 1343
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,3) 6 0 0 8 134
      masks020 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[11]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index012 :
    MixedNaturalRow directData (134 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 134 12 1422 (21,15) 1
  · change directData.mixedMaps[134]!.pairNumbers[12]! = 1422
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,15) 6 4 0 12 134
      masks021 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[12]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index013 :
    MixedNaturalRow directData (134 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 134 13 1485 (22,11) 1
  · change directData.mixedMaps[134]!.pairNumbers[13]! = 1485
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,11) 2 4 4 12 134
      masks022 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[13]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index014 :
    MixedNaturalRow directData (134 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 134 14 1776 (26,34) 1
  · change directData.mixedMaps[134]!.pairNumbers[14]! = 1776
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,34) 2 10 4 2 134
      masks026 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[14]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index015 :
    MixedNaturalRow directData (134 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 134 15 1842 (27,33) 1
  · change directData.mixedMaps[134]!.pairNumbers[15]! = 1842
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,33) 6 2 0 10 134
      masks027 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[15]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index016 :
    MixedNaturalRow directData (134 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 134 16 2238 (33,27) 1
  · change directData.mixedMaps[134]!.pairNumbers[16]! = 2238
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,27) 0 10 6 2 134
      masks033 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[16]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_row_code134_index017 :
    MixedNaturalRow directData (134 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 134 17 2304 (34,26) 1
  · change directData.mixedMaps[134]!.pairNumbers[17]! = 2304
    rw [mixed_numbers_code134]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,26) 4 2 2 10 134
      masks034 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[134]!.signs[17]! = 1
    rw [mixed_signs_code134]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code134 :
    ∀ i : Fin ((mixedCoordinates directData).gram 134).dimension,
      MixedRowSound directData (134 : Fin 256) i := by
  apply mixed_rows_of_natural directData 134 18 mixed_dimension_code134
  intro j
  fin_cases j
  · exact mixed_row_code134_index000
  · exact mixed_row_code134_index001
  · exact mixed_row_code134_index002
  · exact mixed_row_code134_index003
  · exact mixed_row_code134_index004
  · exact mixed_row_code134_index005
  · exact mixed_row_code134_index006
  · exact mixed_row_code134_index007
  · exact mixed_row_code134_index008
  · exact mixed_row_code134_index009
  · exact mixed_row_code134_index010
  · exact mixed_row_code134_index011
  · exact mixed_row_code134_index012
  · exact mixed_row_code134_index013
  · exact mixed_row_code134_index014
  · exact mixed_row_code134_index015
  · exact mixed_row_code134_index016
  · exact mixed_row_code134_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
