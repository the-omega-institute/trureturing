/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code138Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code138 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code138Facts.holo_dimension_code138
   digest: Exact holo_dimension_code138 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers138 : Array Nat := #[18, 147, 401, 636, 855, 1877, 2112, 2247, 85, 212, 1297, 1380, 1341, 1422]
def holoSigns138 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code138 :
    (directData.holoMaps[138]!.representative,
      directData.holoMaps[138]!.pairNumbers,
      directData.holoMaps[138]!.signs) =
        (2,holoNumbers138,holoSigns138) := by
  exact projection_of_list_query directData.holoMaps 138
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers138,holoSigns138) (by decide +kernel)

theorem holo_representative_code138 : directData.holoMaps[138]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers138 holoSigns138 holo_map_data_code138

theorem holo_numbers_code138 : directData.holoMaps[138]!.pairNumbers = holoNumbers138 :=
  map_numbers_of_tuple _ 2 holoNumbers138 holoSigns138 holo_map_data_code138

theorem holo_signs_code138 : directData.holoMaps[138]!.signs = holoSigns138 :=
  map_signs_of_tuple _ 2 holoNumbers138 holoSigns138 holo_map_data_code138

theorem holo_dimension_code138 :
    ((holoCoordinates directData).gram 138).dimension = 14 :=
  holo_dimension_of_queries directData 138 2 14
    holo_representative_code138 holo_gram_dimension002

theorem holo_shape_code138 :
    directData.holoMaps[138]!.representative < 5 ∧
      directData.holoMaps[138]!.signs.size = directData.holoMaps[138]!.pairNumbers.size ∧
      directData.holoMaps[138]!.pairNumbers.size =
        ((holoCoordinates directData).gram 138).dimension := by
  apply holo_shape_of_queries directData 138 2 14
    holo_representative_code138 (by decide)
  · rw [holo_signs_code138]
    decide
  · rw [holo_numbers_code138]
    decide
  · exact holo_gram_dimension002

def mixedNumbers138 : Array Nat := #[18, 150, 422, 691, 960, 2657, 3337, 4017, 86, 218, 1074, 1346, 1417, 1488, 2987, 3667, 4347, 1206, 1142, 1274, 1573, 1705, 1641, 1773, 2035, 2167, 2103, 2235]
def mixedSigns138 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code138 :
    (directData.mixedMaps[138]!.representative,
      directData.mixedMaps[138]!.pairNumbers,
      directData.mixedMaps[138]!.signs) =
        (2,mixedNumbers138,mixedSigns138) := by
  exact projection_of_list_query directData.mixedMaps 138
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers138,mixedSigns138) (by decide +kernel)

theorem mixed_representative_code138 : directData.mixedMaps[138]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers138 mixedSigns138 mixed_map_data_code138

theorem mixed_numbers_code138 : directData.mixedMaps[138]!.pairNumbers = mixedNumbers138 :=
  map_numbers_of_tuple _ 2 mixedNumbers138 mixedSigns138 mixed_map_data_code138

theorem mixed_signs_code138 : directData.mixedMaps[138]!.signs = mixedSigns138 :=
  map_signs_of_tuple _ 2 mixedNumbers138 mixedSigns138 mixed_map_data_code138

theorem mixed_dimension_code138 :
    ((mixedCoordinates directData).gram 138).dimension = 28 :=
  mixed_dimension_of_queries directData 138 2 28
    mixed_representative_code138 mixed_gram_dimension002

theorem mixed_shape_code138 :
    directData.mixedMaps[138]!.representative < 5 ∧
      directData.mixedMaps[138]!.signs.size = directData.mixedMaps[138]!.pairNumbers.size ∧
      directData.mixedMaps[138]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 138).dimension := by
  apply mixed_shape_of_queries directData 138 2 28
    mixed_representative_code138 (by decide)
  · rw [mixed_signs_code138]
    decide
  · rw [mixed_numbers_code138]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
