/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart10
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/RowsPart10.holo_row_code044_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.FactsPart01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code044_index000 :
    HoloNaturalRow directData (44 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 44 0 100 (sortPair 1 34) 1
  · change directData.holoMaps[44]!.pairNumbers[0]! = 100
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 100 (sortPair 1 34) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 1 34) 8 0 4 2 44
      masks001 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[0]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index001 :
    HoloNaturalRow directData (44 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 44 1 289 (sortPair 4 31) 1
  · change directData.holoMaps[44]!.pairNumbers[1]! = 289
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 289 (sortPair 4 31) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 31) 4 0 8 2 44
      masks004 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[1]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index002 :
    HoloNaturalRow directData (44 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 44 2 350 (sortPair 5 30) 1
  · change directData.holoMaps[44]!.pairNumbers[2]! = 350
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 350 (sortPair 5 30) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 30) 12 0 0 2 44
      masks005 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[2]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index003 :
    HoloNaturalRow directData (44 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 44 3 414 (sortPair 6 33) 1
  · change directData.holoMaps[44]!.pairNumbers[3]! = 414
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 414 (sortPair 6 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 33) 12 8 0 10 44
      masks006 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[3]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index004 :
    HoloNaturalRow directData (44 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 44 4 473 (sortPair 7 32) 1
  · change directData.holoMaps[44]!.pairNumbers[4]! = 473
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 473 (sortPair 7 32) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 32) 4 8 8 10 44
      masks007 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[4]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index005 :
    HoloNaturalRow directData (44 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 44 5 594 (sortPair 9 36) 1
  · change directData.holoMaps[44]!.pairNumbers[5]! = 594
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 594 (sortPair 9 36) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 36) 12 4 0 6 44
      masks009 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[5]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index006 :
    HoloNaturalRow directData (44 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 44 6 815 (sortPair 13 35) 1
  · change directData.holoMaps[44]!.pairNumbers[6]! = 815
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 815 (sortPair 13 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 13 35) 8 4 4 6 44
      masks013 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[6]! = 1
    rw [holo_signs_code044]
    decide
  · exact Or.inl rfl

theorem holo_row_code044_index007 :
    HoloNaturalRow directData (44 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 44 7 1154 (sortPair 20 24) (-1)
  · change directData.holoMaps[44]!.pairNumbers[7]! = 1154
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 1154 (sortPair 20 24) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 24) 6 0 10 2 44
      masks020 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[7]! = (-1)
    rw [holo_signs_code044]
    decide
  · exact Or.inr rfl

theorem holo_row_code044_index008 :
    HoloNaturalRow directData (44 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 44 8 1013 (sortPair 17 27) (-1)
  · change directData.holoMaps[44]!.pairNumbers[8]! = 1013
    rw [holo_numbers_code044]
    decide
  · exact row_decode_of_list_query directData 1013 (sortPair 17 27) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 17 27) 10 0 6 2 44
      masks017 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[44]!.signs[8]! = (-1)
    rw [holo_signs_code044]
    decide
  · exact Or.inr rfl

theorem holo_rows_code044 :
    ∀ i : Fin ((holoCoordinates directData).gram 44).dimension,
      HoloRowSound directData (44 : Fin 256) i := by
  apply holo_rows_of_natural directData 44 9 holo_dimension_code044
  intro j
  fin_cases j
  · exact holo_row_code044_index000
  · exact holo_row_code044_index001
  · exact holo_row_code044_index002
  · exact holo_row_code044_index003
  · exact holo_row_code044_index004
  · exact holo_row_code044_index005
  · exact holo_row_code044_index006
  · exact holo_row_code044_index007
  · exact holo_row_code044_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code044_index000 :
    MixedNaturalRow directData (44 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 44 0 101 (1,34) 1
  · change directData.mixedMaps[44]!.pairNumbers[0]! = 101
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (1,34) 8 0 4 2 44
      masks001 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[0]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index001 :
    MixedNaturalRow directData (44 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 44 1 299 (4,31) 1
  · change directData.mixedMaps[44]!.pairNumbers[1]! = 299
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,31) 4 0 8 2 44
      masks004 masks031 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[1]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index002 :
    MixedNaturalRow directData (44 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 44 2 365 (5,30) 1
  · change directData.mixedMaps[44]!.pairNumbers[2]! = 365
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,30) 12 0 0 2 44
      masks005 masks030 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[2]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index003 :
    MixedNaturalRow directData (44 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 44 3 435 (6,33) 1
  · change directData.mixedMaps[44]!.pairNumbers[3]! = 435
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,33) 12 8 0 10 44
      masks006 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[3]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index004 :
    MixedNaturalRow directData (44 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 44 4 501 (7,32) 1
  · change directData.mixedMaps[44]!.pairNumbers[4]! = 501
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,32) 4 8 8 10 44
      masks007 masks032 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[4]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index005 :
    MixedNaturalRow directData (44 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 44 5 639 (9,36) 1
  · change directData.mixedMaps[44]!.pairNumbers[5]! = 639
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,36) 12 4 0 6 44
      masks009 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[5]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index006 :
    MixedNaturalRow directData (44 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 44 6 906 (13,35) 1
  · change directData.mixedMaps[44]!.pairNumbers[6]! = 906
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (13,35) 8 4 4 6 44
      masks013 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[6]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index007 :
    MixedNaturalRow directData (44 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 44 7 2015 (30,5) 1
  · change directData.mixedMaps[44]!.pairNumbers[7]! = 2015
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (30,5) 0 2 12 0 44
      masks030 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[7]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index008 :
    MixedNaturalRow directData (44 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 44 8 2081 (31,4) 1
  · change directData.mixedMaps[44]!.pairNumbers[8]! = 2081
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (31,4) 8 2 4 0 44
      masks031 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[8]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index009 :
    MixedNaturalRow directData (44 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 44 9 2151 (32,7) 1
  · change directData.mixedMaps[44]!.pairNumbers[9]! = 2151
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (32,7) 8 10 4 8 44
      masks032 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[9]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index010 :
    MixedNaturalRow directData (44 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 44 10 2217 (33,6) 1
  · change directData.mixedMaps[44]!.pairNumbers[10]! = 2217
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,6) 0 10 12 8 44
      masks033 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[10]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index011 :
    MixedNaturalRow directData (44 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 44 11 2279 (34,1) 1
  · change directData.mixedMaps[44]!.pairNumbers[11]! = 2279
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,1) 4 2 8 0 44
      masks034 masks001 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[11]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index012 :
    MixedNaturalRow directData (44 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 44 12 2358 (35,13) 1
  · change directData.mixedMaps[44]!.pairNumbers[12]! = 2358
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,13) 4 6 8 4 44
      masks035 masks013 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[12]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index013 :
    MixedNaturalRow directData (44 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 44 13 2421 (36,9) 1
  · change directData.mixedMaps[44]!.pairNumbers[13]! = 2421
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,9) 0 6 12 4 44
      masks036 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[13]! = 1
    rw [mixed_signs_code044]
    decide
  · exact Or.inl rfl

theorem mixed_row_code044_index014 :
    MixedNaturalRow directData (44 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 44 14 1628 (24,20) (-1)
  · change directData.mixedMaps[44]!.pairNumbers[14]! = 1628
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (24,20) 10 2 6 0 44
      masks024 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[14]! = (-1)
    rw [mixed_signs_code044]
    decide
  · exact Or.inr rfl

theorem mixed_row_code044_index015 :
    MixedNaturalRow directData (44 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 44 15 1826 (27,17) (-1)
  · change directData.mixedMaps[44]!.pairNumbers[15]! = 1826
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,17) 6 2 10 0 44
      masks027 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[15]! = (-1)
    rw [mixed_signs_code044]
    decide
  · exact Or.inr rfl

theorem mixed_row_code044_index016 :
    MixedNaturalRow directData (44 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 44 16 1166 (17,27) (-1)
  · change directData.mixedMaps[44]!.pairNumbers[16]! = 1166
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,27) 10 0 6 2 44
      masks017 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[16]! = (-1)
    rw [mixed_signs_code044]
    decide
  · exact Or.inr rfl

theorem mixed_row_code044_index017 :
    MixedNaturalRow directData (44 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 44 17 1364 (20,24) (-1)
  · change directData.mixedMaps[44]!.pairNumbers[17]! = 1364
    rw [mixed_numbers_code044]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,24) 6 0 10 2 44
      masks020 masks024 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[44]!.signs[17]! = (-1)
    rw [mixed_signs_code044]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code044 :
    ∀ i : Fin ((mixedCoordinates directData).gram 44).dimension,
      MixedRowSound directData (44 : Fin 256) i := by
  apply mixed_rows_of_natural directData 44 18 mixed_dimension_code044
  intro j
  fin_cases j
  · exact mixed_row_code044_index000
  · exact mixed_row_code044_index001
  · exact mixed_row_code044_index002
  · exact mixed_row_code044_index003
  · exact mixed_row_code044_index004
  · exact mixed_row_code044_index005
  · exact mixed_row_code044_index006
  · exact mixed_row_code044_index007
  · exact mixed_row_code044_index008
  · exact mixed_row_code044_index009
  · exact mixed_row_code044_index010
  · exact mixed_row_code044_index011
  · exact mixed_row_code044_index012
  · exact mixed_row_code044_index013
  · exact mixed_row_code044_index014
  · exact mixed_row_code044_index015
  · exact mixed_row_code044_index016
  · exact mixed_row_code044_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
