/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code178Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code178 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code178Facts.holo_dimension_code178
   digest: Exact holo_dimension_code178 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers178 : Array Nat := #[260, 1325, 1448, 1408, 1367, 1149, 1714, 2030, 1915]
def holoSigns178 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code178 :
    (directData.holoMaps[178]!.representative,
      directData.holoMaps[178]!.pairNumbers,
      directData.holoMaps[178]!.signs) =
        (3,holoNumbers178,holoSigns178) := by
  exact projection_of_list_query directData.holoMaps 178
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers178,holoSigns178) (by decide +kernel)

theorem holo_representative_code178 : directData.holoMaps[178]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers178 holoSigns178 holo_map_data_code178

theorem holo_numbers_code178 : directData.holoMaps[178]!.pairNumbers = holoNumbers178 :=
  map_numbers_of_tuple _ 3 holoNumbers178 holoSigns178 holo_map_data_code178

theorem holo_signs_code178 : directData.holoMaps[178]!.signs = holoSigns178 :=
  map_signs_of_tuple _ 3 holoNumbers178 holoSigns178 holo_map_data_code178

theorem holo_dimension_code178 :
    ((holoCoordinates directData).gram 178).dimension = 9 :=
  holo_dimension_of_queries directData 178 3 9
    holo_representative_code178 holo_gram_dimension003

theorem holo_shape_code178 :
    directData.holoMaps[178]!.representative < 5 ∧
      directData.holoMaps[178]!.signs.size = directData.holoMaps[178]!.pairNumbers.size ∧
      directData.holoMaps[178]!.pairNumbers.size =
        ((holoCoordinates directData).gram 178).dimension := by
  apply holo_shape_of_queries directData 178 3 9
    holo_representative_code178 (by decide)
  · rw [holo_signs_code178]
    decide
  · rw [holo_numbers_code178]
    decide
  · exact holo_gram_dimension003

def mixedNumbers178 : Array Nat := #[266, 1601, 1799, 1733, 1667, 1339, 2275, 3845, 4043, 3977, 3911, 4358, 4321, 4441, 3395, 3725, 2735, 3065]
def mixedSigns178 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code178 :
    (directData.mixedMaps[178]!.representative,
      directData.mixedMaps[178]!.pairNumbers,
      directData.mixedMaps[178]!.signs) =
        (3,mixedNumbers178,mixedSigns178) := by
  exact projection_of_list_query directData.mixedMaps 178
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers178,mixedSigns178) (by decide +kernel)

theorem mixed_representative_code178 : directData.mixedMaps[178]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers178 mixedSigns178 mixed_map_data_code178

theorem mixed_numbers_code178 : directData.mixedMaps[178]!.pairNumbers = mixedNumbers178 :=
  map_numbers_of_tuple _ 3 mixedNumbers178 mixedSigns178 mixed_map_data_code178

theorem mixed_signs_code178 : directData.mixedMaps[178]!.signs = mixedSigns178 :=
  map_signs_of_tuple _ 3 mixedNumbers178 mixedSigns178 mixed_map_data_code178

theorem mixed_dimension_code178 :
    ((mixedCoordinates directData).gram 178).dimension = 18 :=
  mixed_dimension_of_queries directData 178 3 18
    mixed_representative_code178 mixed_gram_dimension003

theorem mixed_shape_code178 :
    directData.mixedMaps[178]!.representative < 5 ∧
      directData.mixedMaps[178]!.signs.size = directData.mixedMaps[178]!.pairNumbers.size ∧
      directData.mixedMaps[178]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 178).dimension := by
  apply mixed_shape_of_queries directData 178 3 18
    mixed_representative_code178 (by decide)
  · rw [mixed_signs_code178]
    decide
  · rw [mixed_numbers_code178]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
