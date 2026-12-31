/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Code000Pilot
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_shape consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Code000Pilot.holo_shape
   digest: Exact holo_shape prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CodeQueries

/-! Minimal actual code-000 query pilot. Successful kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Code000Pilot

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

private theorem holo_rep : directData.holoMaps[0]!.representative = 0 := by
  exact projection_of_list_query directData.holoMaps 0 BlockMap.representative 0
    (by decide +kernel)

private theorem holo_dimension : directData.holoGrams[0]!.dimension = 67 := by
  exact projection_of_list_query directData.holoGrams 0 ExactGram.dimension 67
    (by decide +kernel)

private theorem mixed_rep : directData.mixedMaps[0]!.representative = 0 := by
  exact projection_of_list_query directData.mixedMaps 0 BlockMap.representative 0
    (by decide +kernel)

private theorem mixed_dimension : directData.mixedGrams[0]!.dimension = 67 := by
  exact projection_of_list_query directData.mixedGrams 0 ExactGram.dimension 67
    (by decide +kernel)

theorem holo_shape :
    directData.holoMaps[0]!.representative < 5 ∧
      directData.holoMaps[0]!.signs.size = directData.holoMaps[0]!.pairNumbers.size ∧
      directData.holoMaps[0]!.pairNumbers.size = ((holoCoordinates directData).gram 0).dimension := by
  apply holo_shape_of_queries directData 0 0 67 holo_rep (by decide)
  · exact projection_of_list_query directData.holoMaps 0
      (fun m : BlockMap => m.signs.size) 67
      (by decide +kernel)
  · exact projection_of_list_query directData.holoMaps 0
      (fun m : BlockMap => m.pairNumbers.size) 67
      (by decide +kernel)
  · exact holo_dimension

theorem mixed_shape :
    directData.mixedMaps[0]!.representative < 5 ∧
      directData.mixedMaps[0]!.signs.size = directData.mixedMaps[0]!.pairNumbers.size ∧
      directData.mixedMaps[0]!.pairNumbers.size = ((mixedCoordinates directData).gram 0).dimension := by
  apply mixed_shape_of_queries directData 0 0 67 mixed_rep (by decide)
  · exact projection_of_list_query directData.mixedMaps 0
      (fun m : BlockMap => m.signs.size) 67
      (by decide +kernel)
  · exact projection_of_list_query directData.mixedMaps 0
      (fun m : BlockMap => m.pairNumbers.size) 67
      (by decide +kernel)
  · exact mixed_dimension

theorem holo_row_zero : HoloNaturalRow directData (0 : Fin 256) 0 := by
  apply holo_natural_row_of_queries directData 0 0 0 (sortPair 0 0) 1
  · exact row_array_entry_of_list_query directData.holoMaps[0]!.pairNumbers 0 0
      (by decide +kernel)
  · exact row_decode_of_list_query directData 0 (sortPair 0 0) (by decide +kernel)
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.holoMaps[0]!.signs 0 1
      (by decide +kernel)
  · exact Or.inl rfl

theorem mixed_row_zero : MixedNaturalRow directData (0 : Fin 256) 0 := by
  apply mixed_natural_row_of_queries directData 0 0 0 (0, 0) 1
  · exact row_array_entry_of_list_query directData.mixedMaps[0]!.pairNumbers 0 0
      (by decide +kernel)
  · decide
  · decide
  · decide
  · decide +kernel
  · apply location_of_list_projection_queries
    · decide +kernel
    · decide +kernel
  · exact row_array_entry_of_list_query directData.mixedMaps[0]!.signs 0 1
      (by decide +kernel)
  · exact Or.inl rfl

end PauliDirectGramDraft.FiniteBlockCertificates.Code000Pilot
