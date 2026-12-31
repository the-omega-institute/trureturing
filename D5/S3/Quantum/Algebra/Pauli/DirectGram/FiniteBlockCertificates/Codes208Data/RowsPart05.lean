/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/RowsPart05.holo_row_code213_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code213_index000 :
    HoloNaturalRow directData (213 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 213 0 247 (sortPair 3 52) 1
  · change directData.holoMaps[213]!.pairNumbers[0]! = 247
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 247 (sortPair 3 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 52) 0 8 5 5 213
      masks003 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[0]! = 1
    rw [holo_signs_code213]
    decide
  · exact Or.inl rfl

theorem holo_row_code213_index001 :
    HoloNaturalRow directData (213 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 213 1 550 (sortPair 8 50) 1
  · change directData.holoMaps[213]!.pairNumbers[1]! = 550
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 550 (sortPair 8 50) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 50) 4 4 1 9 213
      masks008 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[1]! = 1
    rw [holo_signs_code213]
    decide
  · exact Or.inl rfl

theorem holo_row_code213_index002 :
    HoloNaturalRow directData (213 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 213 2 718 (sortPair 11 47) 1
  · change directData.holoMaps[213]!.pairNumbers[2]! = 718
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 718 (sortPair 11 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 47) 4 12 1 1 213
      masks011 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[2]! = 1
    rw [holo_signs_code213]
    decide
  · exact Or.inl rfl

theorem holo_row_code213_index003 :
    HoloNaturalRow directData (213 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 213 3 663 (sortPair 10 48) (-1)
  · change directData.holoMaps[213]!.pairNumbers[3]! = 663
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 663 (sortPair 10 48) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 48) 12 12 9 1 213
      masks010 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[3]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index004 :
    HoloNaturalRow directData (213 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 213 4 607 (sortPair 9 49) (-1)
  · change directData.holoMaps[213]!.pairNumbers[4]! = 607
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 607 (sortPair 9 49) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 49) 12 4 9 9 213
      masks009 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[4]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index005 :
    HoloNaturalRow directData (213 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 213 5 494 (sortPair 7 53) (-1)
  · change directData.holoMaps[213]!.pairNumbers[5]! = 494
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 494 (sortPair 7 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 53) 4 8 1 5 213
      masks007 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[5]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index006 :
    HoloNaturalRow directData (213 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 213 6 936 (sortPair 15 51) (-1)
  · change directData.holoMaps[213]!.pairNumbers[6]! = 936
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 936 (sortPair 15 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 51) 0 12 5 1 213
      masks015 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[6]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index007 :
    HoloNaturalRow directData (213 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 213 7 1922 (sortPair 40 62) (-1)
  · change directData.holoMaps[213]!.pairNumbers[7]! = 1922
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 1922 (sortPair 40 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 40 62) 1 8 4 5 213
      masks040 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[7]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_row_code213_index008 :
    HoloNaturalRow directData (213 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 213 8 1971 (sortPair 42 60) (-1)
  · change directData.holoMaps[213]!.pairNumbers[8]! = 1971
    rw [holo_numbers_code213]
    decide
  · exact row_decode_of_list_query directData 1971 (sortPair 42 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 60) 5 4 0 9 213
      masks042 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[213]!.signs[8]! = (-1)
    rw [holo_signs_code213]
    decide
  · exact Or.inr rfl

theorem holo_rows_code213 :
    ∀ i : Fin ((holoCoordinates directData).gram 213).dimension,
      HoloRowSound directData (213 : Fin 256) i := by
  apply holo_rows_of_natural directData 213 9 holo_dimension_code213
  intro j
  fin_cases j
  · exact holo_row_code213_index000
  · exact holo_row_code213_index001
  · exact holo_row_code213_index002
  · exact holo_row_code213_index003
  · exact holo_row_code213_index004
  · exact holo_row_code213_index005
  · exact holo_row_code213_index006
  · exact holo_row_code213_index007
  · exact holo_row_code213_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code213_index000 :
    MixedNaturalRow directData (213 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 213 0 253 (3,52) 1
  · change directData.mixedMaps[213]!.pairNumbers[0]! = 253
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,52) 0 8 5 5 213
      masks003 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[0]! = 1
    rw [mixed_signs_code213]
    decide
  · exact Or.inl rfl

theorem mixed_row_code213_index001 :
    MixedNaturalRow directData (213 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 213 1 586 (8,50) 1
  · change directData.mixedMaps[213]!.pairNumbers[1]! = 586
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,50) 4 4 1 9 213
      masks008 masks050 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[1]! = 1
    rw [mixed_signs_code213]
    decide
  · exact Or.inl rfl

theorem mixed_row_code213_index002 :
    MixedNaturalRow directData (213 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 213 2 784 (11,47) 1
  · change directData.mixedMaps[213]!.pairNumbers[2]! = 784
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,47) 4 12 1 1 213
      masks011 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[2]! = 1
    rw [mixed_signs_code213]
    decide
  · exact Or.inl rfl

theorem mixed_row_code213_index003 :
    MixedNaturalRow directData (213 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 213 3 718 (10,48) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[3]! = 718
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,48) 12 12 9 1 213
      masks010 masks048 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[3]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index004 :
    MixedNaturalRow directData (213 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 213 4 652 (9,49) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[4]! = 652
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,49) 12 4 9 9 213
      masks009 masks049 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[4]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index005 :
    MixedNaturalRow directData (213 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 213 5 522 (7,53) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[5]! = 522
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,53) 4 8 1 5 213
      masks007 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[5]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index006 :
    MixedNaturalRow directData (213 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 213 6 1056 (15,51) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[6]! = 1056
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,51) 0 12 5 1 213
      masks015 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[6]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index007 :
    MixedNaturalRow directData (213 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 213 7 3160 (47,11) 1
  · change directData.mixedMaps[213]!.pairNumbers[7]! = 3160
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,11) 1 1 4 12 213
      masks047 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[7]! = 1
    rw [mixed_signs_code213]
    decide
  · exact Or.inl rfl

theorem mixed_row_code213_index008 :
    MixedNaturalRow directData (213 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 213 8 3358 (50,8) 1
  · change directData.mixedMaps[213]!.pairNumbers[8]! = 3358
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (50,8) 1 9 4 4 213
      masks050 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[8]! = 1
    rw [mixed_signs_code213]
    decide
  · exact Or.inl rfl

theorem mixed_row_code213_index009 :
    MixedNaturalRow directData (213 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 213 9 3292 (49,9) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[9]! = 3292
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (49,9) 9 9 12 4 213
      masks049 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[9]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index010 :
    MixedNaturalRow directData (213 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 213 10 3226 (48,10) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[10]! = 3226
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (48,10) 9 1 12 12 213
      masks048 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[10]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index011 :
    MixedNaturalRow directData (213 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 213 11 3487 (52,3) 1
  · change directData.mixedMaps[213]!.pairNumbers[11]! = 3487
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,3) 5 5 0 8 213
      masks052 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[11]! = 1
    rw [mixed_signs_code213]
    decide
  · exact Or.inl rfl

theorem mixed_row_code213_index012 :
    MixedNaturalRow directData (213 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 213 12 3432 (51,15) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[12]! = 3432
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,15) 5 1 0 12 213
      masks051 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[12]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index013 :
    MixedNaturalRow directData (213 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 213 13 3558 (53,7) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[13]! = 3558
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,7) 1 5 4 8 213
      masks053 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[13]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index014 :
    MixedNaturalRow directData (213 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 213 14 2742 (40,62) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[14]! = 2742
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,62) 1 8 4 5 213
      masks040 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[14]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index015 :
    MixedNaturalRow directData (213 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 213 15 2874 (42,60) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[15]! = 2874
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,60) 5 4 0 9 213
      masks042 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[15]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index016 :
    MixedNaturalRow directData (213 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 213 16 4062 (60,42) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[16]! = 4062
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,42) 0 9 5 4 213
      masks060 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[16]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_row_code213_index017 :
    MixedNaturalRow directData (213 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 213 17 4194 (62,40) (-1)
  · change directData.mixedMaps[213]!.pairNumbers[17]! = 4194
    rw [mixed_numbers_code213]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,40) 4 5 1 8 213
      masks062 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[213]!.signs[17]! = (-1)
    rw [mixed_signs_code213]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code213 :
    ∀ i : Fin ((mixedCoordinates directData).gram 213).dimension,
      MixedRowSound directData (213 : Fin 256) i := by
  apply mixed_rows_of_natural directData 213 18 mixed_dimension_code213
  intro j
  fin_cases j
  · exact mixed_row_code213_index000
  · exact mixed_row_code213_index001
  · exact mixed_row_code213_index002
  · exact mixed_row_code213_index003
  · exact mixed_row_code213_index004
  · exact mixed_row_code213_index005
  · exact mixed_row_code213_index006
  · exact mixed_row_code213_index007
  · exact mixed_row_code213_index008
  · exact mixed_row_code213_index009
  · exact mixed_row_code213_index010
  · exact mixed_row_code213_index011
  · exact mixed_row_code213_index012
  · exact mixed_row_code213_index013
  · exact mixed_row_code213_index014
  · exact mixed_row_code213_index015
  · exact mixed_row_code213_index016
  · exact mixed_row_code213_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
