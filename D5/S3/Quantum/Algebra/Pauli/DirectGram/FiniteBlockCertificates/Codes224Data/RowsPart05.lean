/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart05
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/RowsPart05.holo_row_code229_index000
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.FactsPart00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.WordMaskFacts

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem holo_row_code229_index000 :
    HoloNaturalRow directData (229 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 229 0 717 (sortPair 11 46) 1
  · change directData.holoMaps[229]!.pairNumbers[0]! = 717
    rw [holo_numbers_code229]
    decide
  · exact row_decode_of_list_query directData 717 (sortPair 11 46) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 11 46) 4 12 1 2 229
      masks011 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[229]!.signs[0]! = 1
    rw [holo_signs_code229]
    decide
  · exact Or.inl rfl

theorem holo_row_code229_index001 :
    HoloNaturalRow directData (229 : Fin 256) 1 := by
  apply holo_natural_row_of_queries directData 229 1 1692 (sortPair 33 42) 1
  · change directData.holoMaps[229]!.pairNumbers[1]! = 1692
    rw [holo_numbers_code229]
    decide
  · exact row_decode_of_list_query directData 1692 (sortPair 33 42) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 33 42) 0 10 5 4 229
      masks033 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[229]!.signs[1]! = 1
    rw [holo_signs_code229]
    decide
  · exact Or.inl rfl

theorem holo_row_code229_index002 :
    HoloNaturalRow directData (229 : Fin 256) 2 := by
  apply holo_natural_row_of_queries directData 229 2 1755 (sortPair 35 40) 1
  · change directData.holoMaps[229]!.pairNumbers[2]! = 1755
    rw [holo_numbers_code229]
    decide
  · exact row_decode_of_list_query directData 1755 (sortPair 35 40) (by decide +kernel)
  · decide
  · decide
  · exact holo_xor_of_masks directData (sortPair 35 40) 4 6 1 8 229
      masks035 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.holoMaps[229]!.signs[2]! = 1
    rw [holo_signs_code229]
    decide
  · exact Or.inl rfl

theorem holo_rows_code229 :
    ∀ i : Fin ((holoCoordinates directData).gram 229).dimension,
      HoloRowSound directData (229 : Fin 256) i := by
  apply holo_rows_of_natural directData 229 3 holo_dimension_code229
  intro j
  fin_cases j
  · exact holo_row_code229_index000
  · exact holo_row_code229_index001
  · exact holo_row_code229_index002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open CachedCodeQueries WordMaskFacts

theorem mixed_row_code229_index000 :
    MixedNaturalRow directData (229 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 229 0 783 (11,46) 1
  · change directData.mixedMaps[229]!.pairNumbers[0]! = 783
    rw [mixed_numbers_code229]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (11,46) 4 12 1 2 229
      masks011 masks046 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[229]!.signs[0]! = 1
    rw [mixed_signs_code229]
    decide
  · exact Or.inl rfl

theorem mixed_row_code229_index001 :
    MixedNaturalRow directData (229 : Fin 256) 1 := by
  apply mixed_natural_row_of_queries directData 229 1 2253 (33,42) 1
  · change directData.mixedMaps[229]!.pairNumbers[1]! = 2253
    rw [mixed_numbers_code229]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (33,42) 0 10 5 4 229
      masks033 masks042 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[229]!.signs[1]! = 1
    rw [mixed_signs_code229]
    decide
  · exact Or.inl rfl

theorem mixed_row_code229_index002 :
    MixedNaturalRow directData (229 : Fin 256) 2 := by
  apply mixed_natural_row_of_queries directData 229 2 2385 (35,40) 1
  · change directData.mixedMaps[229]!.pairNumbers[2]! = 2385
    rw [mixed_numbers_code229]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (35,40) 4 6 1 8 229
      masks035 masks040 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[229]!.signs[2]! = 1
    rw [mixed_signs_code229]
    decide
  · exact Or.inl rfl

theorem mixed_row_code229_index003 :
    MixedNaturalRow directData (229 : Fin 256) 3 := by
  apply mixed_natural_row_of_queries directData 229 3 2715 (40,35) 1
  · change directData.mixedMaps[229]!.pairNumbers[3]! = 2715
    rw [mixed_numbers_code229]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (40,35) 1 8 4 6 229
      masks040 masks035 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[229]!.signs[3]! = 1
    rw [mixed_signs_code229]
    decide
  · exact Or.inl rfl

theorem mixed_row_code229_index004 :
    MixedNaturalRow directData (229 : Fin 256) 4 := by
  apply mixed_natural_row_of_queries directData 229 4 2847 (42,33) 1
  · change directData.mixedMaps[229]!.pairNumbers[4]! = 2847
    rw [mixed_numbers_code229]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (42,33) 5 4 0 10 229
      masks042 masks033 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[229]!.signs[4]! = 1
    rw [mixed_signs_code229]
    decide
  · exact Or.inl rfl

theorem mixed_row_code229_index005 :
    MixedNaturalRow directData (229 : Fin 256) 5 := by
  apply mixed_natural_row_of_queries directData 229 5 3093 (46,11) 1
  · change directData.mixedMaps[229]!.pairNumbers[5]! = 3093
    rw [mixed_numbers_code229]
    decide
  · decide
  · decide
  · decide
  · exact mixed_xor_of_masks directData (46,11) 1 2 4 12 229
      masks046 masks011 (by decide)
  · apply location_of_tuple_query
    decide +kernel
  · change directData.mixedMaps[229]!.signs[5]! = 1
    rw [mixed_signs_code229]
    decide
  · exact Or.inl rfl

theorem mixed_rows_code229 :
    ∀ i : Fin ((mixedCoordinates directData).gram 229).dimension,
      MixedRowSound directData (229 : Fin 256) i := by
  apply mixed_rows_of_natural directData 229 6 mixed_dimension_code229
  intro j
  fin_cases j
  · exact mixed_row_code229_index000
  · exact mixed_row_code229_index001
  · exact mixed_row_code229_index002
  · exact mixed_row_code229_index003
  · exact mixed_row_code229_index004
  · exact mixed_row_code229_index005

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
