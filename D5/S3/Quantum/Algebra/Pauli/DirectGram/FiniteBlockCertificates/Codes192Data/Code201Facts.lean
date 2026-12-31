/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code201Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code201 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code201Facts.holo_dimension_code201
   digest: Exact holo_dimension_code201 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers201 : Array Nat := #[174, 765, 870, 820, 923, 656, 423, 2121, 2179]
def holoSigns201 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code201 :
    (directData.holoMaps[201]!.representative,
      directData.holoMaps[201]!.pairNumbers,
      directData.holoMaps[201]!.signs) =
        (3,holoNumbers201,holoSigns201) := by
  exact projection_of_list_query directData.holoMaps 201
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers201,holoSigns201) (by decide +kernel)

theorem holo_representative_code201 : directData.holoMaps[201]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers201 holoSigns201 holo_map_data_code201

theorem holo_numbers_code201 : directData.holoMaps[201]!.pairNumbers = holoNumbers201 :=
  map_numbers_of_tuple _ 3 holoNumbers201 holoSigns201 holo_map_data_code201

theorem holo_signs_code201 : directData.holoMaps[201]!.signs = holoSigns201 :=
  map_signs_of_tuple _ 3 holoNumbers201 holoSigns201 holo_map_data_code201

theorem holo_dimension_code201 :
    ((holoCoordinates directData).gram 201).dimension = 9 :=
  holo_dimension_of_queries directData 201 3 9
    holo_representative_code201 holo_gram_dimension003

theorem holo_shape_code201 :
    directData.holoMaps[201]!.representative < 5 ∧
      directData.holoMaps[201]!.signs.size = directData.holoMaps[201]!.pairNumbers.size ∧
      directData.holoMaps[201]!.pairNumbers.size =
        ((holoCoordinates directData).gram 201).dimension := by
  apply holo_shape_of_queries directData 201 3 9
    holo_representative_code201 (by decide)
  · rw [holo_signs_code201]
    decide
  · rw [holo_numbers_code201]
    decide
  · exact holo_gram_dimension003

def mixedNumbers201 : Array Nat := #[177, 843, 975, 911, 1043, 711, 444, 2493, 2625, 2561, 2693, 2883, 2820, 2757, 3346, 3610, 4006, 4270]
def mixedSigns201 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code201 :
    (directData.mixedMaps[201]!.representative,
      directData.mixedMaps[201]!.pairNumbers,
      directData.mixedMaps[201]!.signs) =
        (3,mixedNumbers201,mixedSigns201) := by
  exact projection_of_list_query directData.mixedMaps 201
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers201,mixedSigns201) (by decide +kernel)

theorem mixed_representative_code201 : directData.mixedMaps[201]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers201 mixedSigns201 mixed_map_data_code201

theorem mixed_numbers_code201 : directData.mixedMaps[201]!.pairNumbers = mixedNumbers201 :=
  map_numbers_of_tuple _ 3 mixedNumbers201 mixedSigns201 mixed_map_data_code201

theorem mixed_signs_code201 : directData.mixedMaps[201]!.signs = mixedSigns201 :=
  map_signs_of_tuple _ 3 mixedNumbers201 mixedSigns201 mixed_map_data_code201

theorem mixed_dimension_code201 :
    ((mixedCoordinates directData).gram 201).dimension = 18 :=
  mixed_dimension_of_queries directData 201 3 18
    mixed_representative_code201 mixed_gram_dimension003

theorem mixed_shape_code201 :
    directData.mixedMaps[201]!.representative < 5 ∧
      directData.mixedMaps[201]!.signs.size = directData.mixedMaps[201]!.pairNumbers.size ∧
      directData.mixedMaps[201]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 201).dimension := by
  apply mixed_shape_of_queries directData 201 3 18
    mixed_representative_code201 (by decide)
  · rw [mixed_signs_code201]
    decide
  · rw [mixed_numbers_code201]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
