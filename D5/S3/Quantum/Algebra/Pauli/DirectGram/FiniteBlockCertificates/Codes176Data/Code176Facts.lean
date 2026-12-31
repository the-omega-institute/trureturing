/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code176Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code176 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code176Facts.holo_dimension_code176
   digest: Exact holo_dimension_code176 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers176 : Array Nat := #[261, 1605, 1707, 1674, 1640, 1455, 1148, 2051, 1916]
def holoSigns176 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code176 :
    (directData.holoMaps[176]!.representative,
      directData.holoMaps[176]!.pairNumbers,
      directData.holoMaps[176]!.signs) =
        (3,holoNumbers176,holoSigns176) := by
  exact projection_of_list_query directData.holoMaps 176
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers176,holoSigns176) (by decide +kernel)

theorem holo_representative_code176 : directData.holoMaps[176]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers176 holoSigns176 holo_map_data_code176

theorem holo_numbers_code176 : directData.holoMaps[176]!.pairNumbers = holoNumbers176 :=
  map_numbers_of_tuple _ 3 holoNumbers176 holoSigns176 holo_map_data_code176

theorem holo_signs_code176 : directData.holoMaps[176]!.signs = holoSigns176 :=
  map_signs_of_tuple _ 3 holoNumbers176 holoSigns176 holo_map_data_code176

theorem holo_dimension_code176 :
    ((holoCoordinates directData).gram 176).dimension = 9 :=
  holo_dimension_of_queries directData 176 3 9
    holo_representative_code176 holo_gram_dimension003

theorem holo_shape_code176 :
    directData.holoMaps[176]!.representative < 5 ∧
      directData.holoMaps[176]!.signs.size = directData.holoMaps[176]!.pairNumbers.size ∧
      directData.holoMaps[176]!.pairNumbers.size =
        ((holoCoordinates directData).gram 176).dimension := by
  apply holo_shape_of_queries directData 176 3 9
    holo_representative_code176 (by decide)
  · rw [holo_signs_code176]
    decide
  · rw [holo_numbers_code176]
    decide
  · exact holo_gram_dimension003

def mixedNumbers176 : Array Nat := #[267, 2070, 2268, 2202, 2136, 1806, 1338, 3852, 4050, 3984, 3918, 4425, 4374, 4314, 3396, 3792, 2736, 3132]
def mixedSigns176 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code176 :
    (directData.mixedMaps[176]!.representative,
      directData.mixedMaps[176]!.pairNumbers,
      directData.mixedMaps[176]!.signs) =
        (3,mixedNumbers176,mixedSigns176) := by
  exact projection_of_list_query directData.mixedMaps 176
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers176,mixedSigns176) (by decide +kernel)

theorem mixed_representative_code176 : directData.mixedMaps[176]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers176 mixedSigns176 mixed_map_data_code176

theorem mixed_numbers_code176 : directData.mixedMaps[176]!.pairNumbers = mixedNumbers176 :=
  map_numbers_of_tuple _ 3 mixedNumbers176 mixedSigns176 mixed_map_data_code176

theorem mixed_signs_code176 : directData.mixedMaps[176]!.signs = mixedSigns176 :=
  map_signs_of_tuple _ 3 mixedNumbers176 mixedSigns176 mixed_map_data_code176

theorem mixed_dimension_code176 :
    ((mixedCoordinates directData).gram 176).dimension = 18 :=
  mixed_dimension_of_queries directData 176 3 18
    mixed_representative_code176 mixed_gram_dimension003

theorem mixed_shape_code176 :
    directData.mixedMaps[176]!.representative < 5 ∧
      directData.mixedMaps[176]!.signs.size = directData.mixedMaps[176]!.pairNumbers.size ∧
      directData.mixedMaps[176]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 176).dimension := by
  apply mixed_shape_of_queries directData 176 3 18
    mixed_representative_code176 (by decide)
  · rw [mixed_signs_code176]
    decide
  · rw [mixed_numbers_code176]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
