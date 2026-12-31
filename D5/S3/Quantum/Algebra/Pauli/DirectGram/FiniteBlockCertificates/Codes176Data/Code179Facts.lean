/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code179Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code179 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code179Facts.holo_dimension_code179
   digest: Exact holo_dimension_code179 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers179 : Array Nat := #[250, 1315, 1438, 1398, 1357, 1139, 1704, 1925, 2040]
def holoSigns179 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code179 :
    (directData.holoMaps[179]!.representative,
      directData.holoMaps[179]!.pairNumbers,
      directData.holoMaps[179]!.signs) =
        (3,holoNumbers179,holoSigns179) := by
  exact projection_of_list_query directData.holoMaps 179
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers179,holoSigns179) (by decide +kernel)

theorem holo_representative_code179 : directData.holoMaps[179]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers179 holoSigns179 holo_map_data_code179

theorem holo_numbers_code179 : directData.holoMaps[179]!.pairNumbers = holoNumbers179 :=
  map_numbers_of_tuple _ 3 holoNumbers179 holoSigns179 holo_map_data_code179

theorem holo_signs_code179 : directData.holoMaps[179]!.signs = holoSigns179 :=
  map_signs_of_tuple _ 3 holoNumbers179 holoSigns179 holo_map_data_code179

theorem holo_dimension_code179 :
    ((holoCoordinates directData).gram 179).dimension = 9 :=
  holo_dimension_of_queries directData 179 3 9
    holo_representative_code179 holo_gram_dimension003

theorem holo_shape_code179 :
    directData.holoMaps[179]!.representative < 5 ∧
      directData.holoMaps[179]!.signs.size = directData.holoMaps[179]!.pairNumbers.size ∧
      directData.holoMaps[179]!.pairNumbers.size =
        ((holoCoordinates directData).gram 179).dimension := by
  apply holo_shape_of_queries directData 179 3 9
    holo_representative_code179 (by decide)
  · rw [holo_signs_code179]
    decide
  · rw [holo_numbers_code179]
    decide
  · exact holo_gram_dimension003

def mixedNumbers179 : Array Nat := #[256, 1591, 1789, 1723, 1657, 1329, 2265, 3175, 3373, 3307, 3241, 3688, 3651, 3771, 2745, 3075, 4065, 4395]
def mixedSigns179 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code179 :
    (directData.mixedMaps[179]!.representative,
      directData.mixedMaps[179]!.pairNumbers,
      directData.mixedMaps[179]!.signs) =
        (3,mixedNumbers179,mixedSigns179) := by
  exact projection_of_list_query directData.mixedMaps 179
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers179,mixedSigns179) (by decide +kernel)

theorem mixed_representative_code179 : directData.mixedMaps[179]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers179 mixedSigns179 mixed_map_data_code179

theorem mixed_numbers_code179 : directData.mixedMaps[179]!.pairNumbers = mixedNumbers179 :=
  map_numbers_of_tuple _ 3 mixedNumbers179 mixedSigns179 mixed_map_data_code179

theorem mixed_signs_code179 : directData.mixedMaps[179]!.signs = mixedSigns179 :=
  map_signs_of_tuple _ 3 mixedNumbers179 mixedSigns179 mixed_map_data_code179

theorem mixed_dimension_code179 :
    ((mixedCoordinates directData).gram 179).dimension = 18 :=
  mixed_dimension_of_queries directData 179 3 18
    mixed_representative_code179 mixed_gram_dimension003

theorem mixed_shape_code179 :
    directData.mixedMaps[179]!.representative < 5 ∧
      directData.mixedMaps[179]!.signs.size = directData.mixedMaps[179]!.pairNumbers.size ∧
      directData.mixedMaps[179]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 179).dimension := by
  apply mixed_shape_of_queries directData 179 3 18
    mixed_representative_code179 (by decide)
  · rw [mixed_signs_code179]
    decide
  · rw [mixed_numbers_code179]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
