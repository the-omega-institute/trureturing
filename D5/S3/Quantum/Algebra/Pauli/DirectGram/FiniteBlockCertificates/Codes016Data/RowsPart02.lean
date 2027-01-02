/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/RowsPart02.holo_row_code020_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes016Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code020_index000 :
    HoloNaturalRow directData (20 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 20 0 61 (sortPair 0 61) 1
  · change directData.holoMaps[20]!.pairNumbers[0]! = 61
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 61 (sortPair 0 61) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 0 61) 0 0 4 1 20
      masks000 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[0]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index001 :
    HoloNaturalRow directData (20 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 20 1 315 (sortPair 4 57) 1
  · change directData.holoMaps[20]!.pairNumbers[1]! = 315
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 315 (sortPair 4 57) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 4 57) 4 0 0 1 20
      masks004 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[1]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index002 :
    HoloNaturalRow directData (20 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 20 2 378 (sortPair 5 58) 1
  · change directData.holoMaps[20]!.pairNumbers[2]! = 378
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 378 (sortPair 5 58) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 5 58) 12 0 8 1 20
      masks005 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[2]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index003 :
    HoloNaturalRow directData (20 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 20 3 440 (sortPair 6 59) 1
  · change directData.holoMaps[20]!.pairNumbers[3]! = 440
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 440 (sortPair 6 59) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 6 59) 12 8 8 9 20
      masks006 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[3]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index004 :
    HoloNaturalRow directData (20 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 20 4 501 (sortPair 7 60) 1
  · change directData.holoMaps[20]!.pairNumbers[4]! = 501
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 501 (sortPair 7 60) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 60) 4 8 0 9 20
      masks007 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[4]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index005 :
    HoloNaturalRow directData (20 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 20 5 1194 (sortPair 20 64) 1
  · change directData.holoMaps[20]!.pairNumbers[5]! = 1194
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1194 (sortPair 20 64) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 20 64) 6 0 2 1 20
      masks020 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[5]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index006 :
    HoloNaturalRow directData (20 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 20 6 1496 (sortPair 27 65) 1
  · change directData.holoMaps[20]!.pairNumbers[6]! = 1496
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1496 (sortPair 27 65) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 27 65) 6 2 2 3 20
      masks027 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[6]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index007 :
    HoloNaturalRow directData (20 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 20 7 1749 (sortPair 34 66) 1
  · change directData.holoMaps[20]!.pairNumbers[7]! = 1749
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1749 (sortPair 34 66) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 34 66) 4 2 0 3 20
      masks034 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[7]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index008 :
    HoloNaturalRow directData (20 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 20 8 563 (sortPair 8 63) 1
  · change directData.holoMaps[20]!.pairNumbers[8]! = 563
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 563 (sortPair 8 63) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 63) 4 4 0 5 20
      masks008 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[8]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index009 :
    HoloNaturalRow directData (20 : Fin 256) 9 := by
  apply holo_natural_row_of_queries directData 20 9 788 (sortPair 12 62) 1
  · change directData.holoMaps[20]!.pairNumbers[9]! = 788
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 788 (sortPair 12 62) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 12 62) 0 4 4 5 20
      masks012 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[9]! = 1
    rw [holo_signs_code020]
    decide
  · exact Or.inl rfl

theorem holo_row_code020_index010 :
    HoloNaturalRow directData (20 : Fin 256) 10 := by
  apply holo_natural_row_of_queries directData 20 10 1933 (sortPair 41 47) (-1)
  · change directData.holoMaps[20]!.pairNumbers[10]! = 1933
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1933 (sortPair 41 47) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 41 47) 5 0 1 1 20
      masks041 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[10]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_row_code020_index011 :
    HoloNaturalRow directData (20 : Fin 256) 11 := by
  apply holo_natural_row_of_queries directData 20 11 1827 (sortPair 37 51) (-1)
  · change directData.holoMaps[20]!.pairNumbers[11]! = 1827
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1827 (sortPair 37 51) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 37 51) 1 0 5 1 20
      masks037 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[11]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_row_code020_index012 :
    HoloNaturalRow directData (20 : Fin 256) 12 := by
  apply holo_natural_row_of_queries directData 20 12 1987 (sortPair 43 52) (-1)
  · change directData.holoMaps[20]!.pairNumbers[12]! = 1987
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1987 (sortPair 43 52) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 43 52) 1 4 5 5 20
      masks043 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[12]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_row_code020_index013 :
    HoloNaturalRow directData (20 : Fin 256) 13 := by
  apply holo_natural_row_of_queries directData 20 13 1964 (sortPair 42 53) (-1)
  · change directData.holoMaps[20]!.pairNumbers[13]! = 1964
    rw [holo_numbers_code020]
    decide
  · exact row_decode_of_list_query directData 1964 (sortPair 42 53) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 42 53) 5 4 1 5 20
      masks042 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[20]!.signs[13]! = (-1)
    rw [holo_signs_code020]
    decide
  · exact Or.inr rfl

theorem holo_rows_code020 :
    ∀ i : Fin ((holoCoordinates directData).gram 20).dimension,
      HoloRowSound directData (20 : Fin 256) i := by
  apply holo_rows_of_natural directData 20 14 holo_dimension_code020
  intro j
  fin_cases j
  · exact holo_row_code020_index000
  · exact holo_row_code020_index001
  · exact holo_row_code020_index002
  · exact holo_row_code020_index003
  · exact holo_row_code020_index004
  · exact holo_row_code020_index005
  · exact holo_row_code020_index006
  · exact holo_row_code020_index007
  · exact holo_row_code020_index008
  · exact holo_row_code020_index009
  · exact holo_row_code020_index010
  · exact holo_row_code020_index011
  · exact holo_row_code020_index012
  · exact holo_row_code020_index013

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code020_index000 :
    MixedNaturalRow directData (20 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 20 0 61 (0,61) 1
  · change directData.mixedMaps[20]!.pairNumbers[0]! = 61
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (0,61) 0 0 4 1 20
      masks000 masks061 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[0]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index001 :
    MixedNaturalRow directData (20 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 20 1 325 (4,57) 1
  · change directData.mixedMaps[20]!.pairNumbers[1]! = 325
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (4,57) 4 0 0 1 20
      masks004 masks057 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[1]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index002 :
    MixedNaturalRow directData (20 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 20 2 393 (5,58) 1
  · change directData.mixedMaps[20]!.pairNumbers[2]! = 393
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (5,58) 12 0 8 1 20
      masks005 masks058 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[2]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index003 :
    MixedNaturalRow directData (20 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 20 3 461 (6,59) 1
  · change directData.mixedMaps[20]!.pairNumbers[3]! = 461
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (6,59) 12 8 8 9 20
      masks006 masks059 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[3]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index004 :
    MixedNaturalRow directData (20 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 20 4 529 (7,60) 1
  · change directData.mixedMaps[20]!.pairNumbers[4]! = 529
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,60) 4 8 0 9 20
      masks007 masks060 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[4]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index005 :
    MixedNaturalRow directData (20 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 20 5 1404 (20,64) 1
  · change directData.mixedMaps[20]!.pairNumbers[5]! = 1404
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,64) 6 0 2 1 20
      masks020 masks064 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[5]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index006 :
    MixedNaturalRow directData (20 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 20 6 1874 (27,65) 1
  · change directData.mixedMaps[20]!.pairNumbers[6]! = 1874
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (27,65) 6 2 2 3 20
      masks027 masks065 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[6]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index007 :
    MixedNaturalRow directData (20 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 20 7 2344 (34,66) 1
  · change directData.mixedMaps[20]!.pairNumbers[7]! = 2344
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (34,66) 4 2 0 3 20
      masks034 masks066 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[7]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index008 :
    MixedNaturalRow directData (20 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 20 8 599 (8,63) 1
  · change directData.mixedMaps[20]!.pairNumbers[8]! = 599
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,63) 4 4 0 5 20
      masks008 masks063 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[8]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index009 :
    MixedNaturalRow directData (20 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 20 9 866 (12,62) 1
  · change directData.mixedMaps[20]!.pairNumbers[9]! = 866
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (12,62) 0 4 4 5 20
      masks012 masks062 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[9]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index010 :
    MixedNaturalRow directData (20 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 20 10 3823 (57,4) 1
  · change directData.mixedMaps[20]!.pairNumbers[10]! = 3823
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (57,4) 0 1 4 0 20
      masks057 masks004 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[10]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index011 :
    MixedNaturalRow directData (20 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 20 11 3891 (58,5) 1
  · change directData.mixedMaps[20]!.pairNumbers[11]! = 3891
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (58,5) 8 1 12 0 20
      masks058 masks005 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[11]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index012 :
    MixedNaturalRow directData (20 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 20 12 3959 (59,6) 1
  · change directData.mixedMaps[20]!.pairNumbers[12]! = 3959
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (59,6) 8 9 12 8 20
      masks059 masks006 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[12]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index013 :
    MixedNaturalRow directData (20 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 20 13 4027 (60,7) 1
  · change directData.mixedMaps[20]!.pairNumbers[13]! = 4027
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (60,7) 0 9 4 8 20
      masks060 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[13]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index014 :
    MixedNaturalRow directData (20 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 20 14 4308 (64,20) 1
  · change directData.mixedMaps[20]!.pairNumbers[14]! = 4308
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (64,20) 2 1 6 0 20
      masks064 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[14]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index015 :
    MixedNaturalRow directData (20 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 20 15 4382 (65,27) 1
  · change directData.mixedMaps[20]!.pairNumbers[15]! = 4382
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (65,27) 2 3 6 2 20
      masks065 masks027 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[15]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index016 :
    MixedNaturalRow directData (20 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 20 16 4456 (66,34) 1
  · change directData.mixedMaps[20]!.pairNumbers[16]! = 4456
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (66,34) 0 3 4 2 20
      masks066 masks034 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[16]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index017 :
    MixedNaturalRow directData (20 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 20 17 4087 (61,0) 1
  · change directData.mixedMaps[20]!.pairNumbers[17]! = 4087
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (61,0) 4 1 0 0 20
      masks061 masks000 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[17]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index018 :
    MixedNaturalRow directData (20 : Fin 256) 18 := by
  apply mixed_natural_row_of_queries directData 20 18 4166 (62,12) 1
  · change directData.mixedMaps[20]!.pairNumbers[18]! = 4166
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (62,12) 4 5 0 4 20
      masks062 masks012 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[18]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index019 :
    MixedNaturalRow directData (20 : Fin 256) 19 := by
  apply mixed_natural_row_of_queries directData 20 19 4229 (63,8) 1
  · change directData.mixedMaps[20]!.pairNumbers[19]! = 4229
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (63,8) 0 5 4 4 20
      masks063 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[19]! = 1
    rw [mixed_signs_code020]
    decide
  · exact Or.inl rfl

theorem mixed_row_code020_index020 :
    MixedNaturalRow directData (20 : Fin 256) 20 := by
  apply mixed_natural_row_of_queries directData 20 20 3190 (47,41) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[20]! = 3190
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (47,41) 1 1 5 0 20
      masks047 masks041 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[20]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index021 :
    MixedNaturalRow directData (20 : Fin 256) 21 := by
  apply mixed_natural_row_of_queries directData 20 21 3454 (51,37) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[21]! = 3454
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (51,37) 5 1 1 0 20
      masks051 masks037 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[21]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index022 :
    MixedNaturalRow directData (20 : Fin 256) 22 := by
  apply mixed_natural_row_of_queries directData 20 22 3527 (52,43) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[22]! = 3527
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (52,43) 5 5 1 4 20
      masks052 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[22]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index023 :
    MixedNaturalRow directData (20 : Fin 256) 23 := by
  apply mixed_natural_row_of_queries directData 20 23 3593 (53,42) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[23]! = 3593
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (53,42) 1 5 5 4 20
      masks053 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[23]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index024 :
    MixedNaturalRow directData (20 : Fin 256) 24 := by
  apply mixed_natural_row_of_queries directData 20 24 2530 (37,51) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[24]! = 2530
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (37,51) 1 0 5 1 20
      masks037 masks051 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[24]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index025 :
    MixedNaturalRow directData (20 : Fin 256) 25 := by
  apply mixed_natural_row_of_queries directData 20 25 2794 (41,47) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[25]! = 2794
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (41,47) 5 0 1 1 20
      masks041 masks047 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[25]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index026 :
    MixedNaturalRow directData (20 : Fin 256) 26 := by
  apply mixed_natural_row_of_queries directData 20 26 2867 (42,53) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[26]! = 2867
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,53) 5 4 1 5 20
      masks042 masks053 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[26]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_row_code020_index027 :
    MixedNaturalRow directData (20 : Fin 256) 27 := by
  apply mixed_natural_row_of_queries directData 20 27 2933 (43,52) (-1)
  · change directData.mixedMaps[20]!.pairNumbers[27]! = 2933
    rw [mixed_numbers_code020]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,52) 1 4 5 5 20
      masks043 masks052 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[20]!.signs[27]! = (-1)
    rw [mixed_signs_code020]
    decide
  · exact Or.inr rfl

theorem mixed_rows_code020 :
    ∀ i : Fin ((mixedCoordinates directData).gram 20).dimension,
      MixedRowSound directData (20 : Fin 256) i := by
  apply mixed_rows_of_natural directData 20 28 mixed_dimension_code020
  intro j
  fin_cases j
  · exact mixed_row_code020_index000
  · exact mixed_row_code020_index001
  · exact mixed_row_code020_index002
  · exact mixed_row_code020_index003
  · exact mixed_row_code020_index004
  · exact mixed_row_code020_index005
  · exact mixed_row_code020_index006
  · exact mixed_row_code020_index007
  · exact mixed_row_code020_index008
  · exact mixed_row_code020_index009
  · exact mixed_row_code020_index010
  · exact mixed_row_code020_index011
  · exact mixed_row_code020_index012
  · exact mixed_row_code020_index013
  · exact mixed_row_code020_index014
  · exact mixed_row_code020_index015
  · exact mixed_row_code020_index016
  · exact mixed_row_code020_index017
  · exact mixed_row_code020_index018
  · exact mixed_row_code020_index019
  · exact mixed_row_code020_index020
  · exact mixed_row_code020_index021
  · exact mixed_row_code020_index022
  · exact mixed_row_code020_index023
  · exact mixed_row_code020_index024
  · exact mixed_row_code020_index025
  · exact mixed_row_code020_index026
  · exact mixed_row_code020_index027

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
