/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart01.holo_row_code225_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code225_index000 :
    HoloNaturalRow directData (225 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 225 0 931 (sortPair 15 46) 1
  · change directData.holoMaps[225]!.pairNumbers[0]! = 931
    rw [holo_numbers_code225]
    decide
  · exact row_decode_of_list_query directData 931 (sortPair 15 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 15 46) 0 12 1 2 225
      masks015 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[225]!.signs[0]! = 1
    rw [holo_signs_code225]
    decide
  · exact Or.inl rfl

theorem holo_row_code225_index001 :
    HoloNaturalRow directData (225 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 225 1 1693 (sortPair 33 43) 1
  · change directData.holoMaps[225]!.pairNumbers[1]! = 1693
    rw [holo_numbers_code225]
    decide
  · exact row_decode_of_list_query directData 1693 (sortPair 33 43) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 43) 0 10 1 4 225
      masks033 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[225]!.signs[1]! = 1
    rw [holo_signs_code225]
    decide
  · exact Or.inl rfl

theorem holo_row_code225_index002 :
    HoloNaturalRow directData (225 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 225 2 1786 (sortPair 36 40) 1
  · change directData.holoMaps[225]!.pairNumbers[2]! = 1786
    rw [holo_numbers_code225]
    decide
  · exact row_decode_of_list_query directData 1786 (sortPair 36 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 36 40) 0 6 1 8 225
      masks036 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[225]!.signs[2]! = 1
    rw [holo_signs_code225]
    decide
  · exact Or.inl rfl

theorem holo_rows_code225 :
    ∀ i : Fin ((holoCoordinates directData).gram 225).dimension,
      HoloRowSound directData (225 : Fin 256) i := by
  apply holo_rows_of_natural directData 225 3 holo_dimension_code225
  intro j
  fin_cases j
  · exact holo_row_code225_index000
  · exact holo_row_code225_index001
  · exact holo_row_code225_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code225_index000 :
    MixedNaturalRow directData (225 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 225 0 1051 (15,46) 1
  · change directData.mixedMaps[225]!.pairNumbers[0]! = 1051
    rw [mixed_numbers_code225]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (15,46) 0 12 1 2 225
      masks015 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[225]!.signs[0]! = 1
    rw [mixed_signs_code225]
    decide
  · exact Or.inl rfl

theorem mixed_row_code225_index001 :
    MixedNaturalRow directData (225 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 225 1 2254 (33,43) 1
  · change directData.mixedMaps[225]!.pairNumbers[1]! = 2254
    rw [mixed_numbers_code225]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,43) 0 10 1 4 225
      masks033 masks043 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[225]!.signs[1]! = 1
    rw [mixed_signs_code225]
    decide
  · exact Or.inl rfl

theorem mixed_row_code225_index002 :
    MixedNaturalRow directData (225 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 225 2 2452 (36,40) 1
  · change directData.mixedMaps[225]!.pairNumbers[2]! = 2452
    rw [mixed_numbers_code225]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (36,40) 0 6 1 8 225
      masks036 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[225]!.signs[2]! = 1
    rw [mixed_signs_code225]
    decide
  · exact Or.inl rfl

theorem mixed_row_code225_index003 :
    MixedNaturalRow directData (225 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 225 3 2716 (40,36) 1
  · change directData.mixedMaps[225]!.pairNumbers[3]! = 2716
    rw [mixed_numbers_code225]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,36) 1 8 0 6 225
      masks040 masks036 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[225]!.signs[3]! = 1
    rw [mixed_signs_code225]
    decide
  · exact Or.inl rfl

theorem mixed_row_code225_index004 :
    MixedNaturalRow directData (225 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 225 4 2914 (43,33) 1
  · change directData.mixedMaps[225]!.pairNumbers[4]! = 2914
    rw [mixed_numbers_code225]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (43,33) 1 4 0 10 225
      masks043 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[225]!.signs[4]! = 1
    rw [mixed_signs_code225]
    decide
  · exact Or.inl rfl

theorem mixed_row_code225_index005 :
    MixedNaturalRow directData (225 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 225 5 3097 (46,15) 1
  · change directData.mixedMaps[225]!.pairNumbers[5]! = 3097
    rw [mixed_numbers_code225]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,15) 1 2 0 12 225
      masks046 masks015 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[225]!.signs[5]! = 1
    rw [mixed_signs_code225]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code225 :
    ∀ i : Fin ((mixedCoordinates directData).gram 225).dimension,
      MixedRowSound directData (225 : Fin 256) i := by
  apply mixed_rows_of_natural directData 225 6 mixed_dimension_code225
  intro j
  fin_cases j
  · exact mixed_row_code225_index000
  · exact mixed_row_code225_index001
  · exact mixed_row_code225_index002
  · exact mixed_row_code225_index003
  · exact mixed_row_code225_index004
  · exact mixed_row_code225_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
