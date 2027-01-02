/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart06
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/RowsPart06.holo_row_code198_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code198_index000 :
    HoloNaturalRow directData (198 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 198 0 216 (sortPair 3 21) 1
  · change directData.holoMaps[198]!.pairNumbers[0]! = 216
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 216 (sortPair 3 21) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 3 21) 0 8 6 4 198
      masks003 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[0]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index001 :
    HoloNaturalRow directData (198 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 198 1 519 (sortPair 8 19) 1
  · change directData.holoMaps[198]!.pairNumbers[1]! = 519
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 519 (sortPair 8 19) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 8 19) 4 4 2 8 198
      masks008 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[1]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index002 :
    HoloNaturalRow directData (198 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 198 2 687 (sortPair 11 16) 1
  · change directData.holoMaps[198]!.pairNumbers[2]! = 687
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 687 (sortPair 11 16) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 16) 4 12 2 0 198
      masks011 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[2]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index003 :
    HoloNaturalRow directData (198 : Fin 256) 3 := by
  apply holo_natural_row_of_queries directData 198 3 632 (sortPair 10 17) (-1)
  · change directData.holoMaps[198]!.pairNumbers[3]! = 632
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 632 (sortPair 10 17) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 10 17) 12 12 10 0 198
      masks010 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[3]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index004 :
    HoloNaturalRow directData (198 : Fin 256) 4 := by
  apply holo_natural_row_of_queries directData 198 4 576 (sortPair 9 18) (-1)
  · change directData.holoMaps[198]!.pairNumbers[4]! = 576
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 576 (sortPair 9 18) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 9 18) 12 4 10 8 198
      masks009 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[4]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index005 :
    HoloNaturalRow directData (198 : Fin 256) 5 := by
  apply holo_natural_row_of_queries directData 198 5 463 (sortPair 7 22) (-1)
  · change directData.holoMaps[198]!.pairNumbers[5]! = 463
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 463 (sortPair 7 22) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 7 22) 4 8 2 4 198
      masks007 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[5]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index006 :
    HoloNaturalRow directData (198 : Fin 256) 6 := by
  apply holo_natural_row_of_queries directData 198 6 905 (sortPair 15 20) (-1)
  · change directData.holoMaps[198]!.pairNumbers[6]! = 905
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 905 (sortPair 15 20) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 20) 0 12 6 0 198
      masks015 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[6]! = (-1)
    rw [holo_signs_code198]
    decide
  · exact Or.inr rfl

theorem holo_row_code198_index007 :
    HoloNaturalRow directData (198 : Fin 256) 7 := by
  apply holo_natural_row_of_queries directData 198 7 1426 (sortPair 26 35) 1
  · change directData.holoMaps[198]!.pairNumbers[7]! = 1426
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 1426 (sortPair 26 35) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 26 35) 2 10 4 6 198
      masks026 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[7]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_row_code198_index008 :
    HoloNaturalRow directData (198 : Fin 256) 8 := by
  apply holo_natural_row_of_queries directData 198 8 1503 (sortPair 28 33) 1
  · change directData.holoMaps[198]!.pairNumbers[8]! = 1503
    rw [holo_numbers_code198]
    decide
  · exact row_decode_of_list_query directData 1503 (sortPair 28 33) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 28 33) 6 6 0 10 198
      masks028 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[198]!.signs[8]! = 1
    rw [holo_signs_code198]
    decide
  · exact Or.inl rfl

theorem holo_rows_code198 :
    ∀ i : Fin ((holoCoordinates directData).gram 198).dimension,
      HoloRowSound directData (198 : Fin 256) i := by
  apply holo_rows_of_natural directData 198 9 holo_dimension_code198
  intro j
  fin_cases j
  · exact holo_row_code198_index000
  · exact holo_row_code198_index001
  · exact holo_row_code198_index002
  · exact holo_row_code198_index003
  · exact holo_row_code198_index004
  · exact holo_row_code198_index005
  · exact holo_row_code198_index006
  · exact holo_row_code198_index007
  · exact holo_row_code198_index008

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code198_index000 :
    MixedNaturalRow directData (198 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 198 0 222 (3,21) 1
  · change directData.mixedMaps[198]!.pairNumbers[0]! = 222
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (3,21) 0 8 6 4 198
      masks003 masks021 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[0]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index001 :
    MixedNaturalRow directData (198 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 198 1 555 (8,19) 1
  · change directData.mixedMaps[198]!.pairNumbers[1]! = 555
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (8,19) 4 4 2 8 198
      masks008 masks019 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[1]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index002 :
    MixedNaturalRow directData (198 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 198 2 753 (11,16) 1
  · change directData.mixedMaps[198]!.pairNumbers[2]! = 753
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,16) 4 12 2 0 198
      masks011 masks016 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[2]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index003 :
    MixedNaturalRow directData (198 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 198 3 687 (10,17) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[3]! = 687
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (10,17) 12 12 10 0 198
      masks010 masks017 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[3]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index004 :
    MixedNaturalRow directData (198 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 198 4 621 (9,18) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[4]! = 621
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (9,18) 12 4 10 8 198
      masks009 masks018 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[4]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index005 :
    MixedNaturalRow directData (198 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 198 5 491 (7,22) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[5]! = 491
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (7,22) 4 8 2 4 198
      masks007 masks022 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[5]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index006 :
    MixedNaturalRow directData (198 : Fin 256) 6 := by
  apply mixed_natural_row_of_queries directData 198 6 1025 (15,20) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[6]! = 1025
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,20) 0 12 6 0 198
      masks015 masks020 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[6]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index007 :
    MixedNaturalRow directData (198 : Fin 256) 7 := by
  apply mixed_natural_row_of_queries directData 198 7 1083 (16,11) 1
  · change directData.mixedMaps[198]!.pairNumbers[7]! = 1083
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (16,11) 2 0 4 12 198
      masks016 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[7]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index008 :
    MixedNaturalRow directData (198 : Fin 256) 8 := by
  apply mixed_natural_row_of_queries directData 198 8 1281 (19,8) 1
  · change directData.mixedMaps[198]!.pairNumbers[8]! = 1281
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (19,8) 2 8 4 4 198
      masks019 masks008 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[8]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index009 :
    MixedNaturalRow directData (198 : Fin 256) 9 := by
  apply mixed_natural_row_of_queries directData 198 9 1215 (18,9) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[9]! = 1215
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (18,9) 10 8 12 4 198
      masks018 masks009 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[9]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index010 :
    MixedNaturalRow directData (198 : Fin 256) 10 := by
  apply mixed_natural_row_of_queries directData 198 10 1149 (17,10) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[10]! = 1149
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (17,10) 10 0 12 12 198
      masks017 masks010 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[10]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index011 :
    MixedNaturalRow directData (198 : Fin 256) 11 := by
  apply mixed_natural_row_of_queries directData 198 11 1410 (21,3) 1
  · change directData.mixedMaps[198]!.pairNumbers[11]! = 1410
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (21,3) 6 4 0 8 198
      masks021 masks003 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[11]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index012 :
    MixedNaturalRow directData (198 : Fin 256) 12 := by
  apply mixed_natural_row_of_queries directData 198 12 1355 (20,15) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[12]! = 1355
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (20,15) 6 0 0 12 198
      masks020 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[12]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index013 :
    MixedNaturalRow directData (198 : Fin 256) 13 := by
  apply mixed_natural_row_of_queries directData 198 13 1481 (22,7) (-1)
  · change directData.mixedMaps[198]!.pairNumbers[13]! = 1481
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (22,7) 2 4 4 8 198
      masks022 masks007 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[13]! = (-1)
    rw [mixed_signs_code198]
    decide
  · exact Or.inr rfl

theorem mixed_row_code198_index014 :
    MixedNaturalRow directData (198 : Fin 256) 14 := by
  apply mixed_natural_row_of_queries directData 198 14 1777 (26,35) 1
  · change directData.mixedMaps[198]!.pairNumbers[14]! = 1777
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (26,35) 2 10 4 6 198
      masks026 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[14]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index015 :
    MixedNaturalRow directData (198 : Fin 256) 15 := by
  apply mixed_natural_row_of_queries directData 198 15 1909 (28,33) 1
  · change directData.mixedMaps[198]!.pairNumbers[15]! = 1909
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (28,33) 6 6 0 10 198
      masks028 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[15]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index016 :
    MixedNaturalRow directData (198 : Fin 256) 16 := by
  apply mixed_natural_row_of_queries directData 198 16 2239 (33,28) 1
  · change directData.mixedMaps[198]!.pairNumbers[16]! = 2239
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,28) 0 10 6 6 198
      masks033 masks028 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[16]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_row_code198_index017 :
    MixedNaturalRow directData (198 : Fin 256) 17 := by
  apply mixed_natural_row_of_queries directData 198 17 2371 (35,26) 1
  · change directData.mixedMaps[198]!.pairNumbers[17]! = 2371
    rw [mixed_numbers_code198]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,26) 4 6 2 10 198
      masks035 masks026 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[198]!.signs[17]! = 1
    rw [mixed_signs_code198]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code198 :
    ∀ i : Fin ((mixedCoordinates directData).gram 198).dimension,
      MixedRowSound directData (198 : Fin 256) i := by
  apply mixed_rows_of_natural directData 198 18 mixed_dimension_code198
  intro j
  fin_cases j
  · exact mixed_row_code198_index000
  · exact mixed_row_code198_index001
  · exact mixed_row_code198_index002
  · exact mixed_row_code198_index003
  · exact mixed_row_code198_index004
  · exact mixed_row_code198_index005
  · exact mixed_row_code198_index006
  · exact mixed_row_code198_index007
  · exact mixed_row_code198_index008
  · exact mixed_row_code198_index009
  · exact mixed_row_code198_index010
  · exact mixed_row_code198_index011
  · exact mixed_row_code198_index012
  · exact mixed_row_code198_index013
  · exact mixed_row_code198_index014
  · exact mixed_row_code198_index015
  · exact mixed_row_code198_index016
  · exact mixed_row_code198_index017

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
