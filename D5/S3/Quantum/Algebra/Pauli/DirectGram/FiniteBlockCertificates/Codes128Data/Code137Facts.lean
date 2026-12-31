/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code137Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code137 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code137Facts.holo_dimension_code137
   digest: Exact holo_dimension_code137 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers137 : Array Nat := #[39, 168, 422, 657, 876, 1079, 1395, 1662, 106, 233, 2080, 2115, 2100, 2133]
def holoSigns137 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code137 :
    (directData.holoMaps[137]!.representative,
      directData.holoMaps[137]!.pairNumbers,
      directData.holoMaps[137]!.signs) =
        (2,holoNumbers137,holoSigns137) := by
  exact projection_of_list_query directData.holoMaps 137
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers137,holoSigns137) (by decide +kernel)

theorem holo_representative_code137 : directData.holoMaps[137]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers137 holoSigns137 holo_map_data_code137

theorem holo_numbers_code137 : directData.holoMaps[137]!.pairNumbers = holoNumbers137 :=
  map_numbers_of_tuple _ 2 holoNumbers137 holoSigns137 holo_map_data_code137

theorem holo_signs_code137 : directData.holoMaps[137]!.signs = holoSigns137 :=
  map_signs_of_tuple _ 2 holoNumbers137 holoSigns137 holo_map_data_code137

theorem holo_dimension_code137 :
    ((holoCoordinates directData).gram 137).dimension = 14 :=
  holo_dimension_of_queries directData 137 2 14
    holo_representative_code137 holo_gram_dimension002

theorem holo_shape_code137 :
    directData.holoMaps[137]!.representative < 5 ∧
      directData.holoMaps[137]!.signs.size = directData.holoMaps[137]!.pairNumbers.size ∧
      directData.holoMaps[137]!.pairNumbers.size =
        ((holoCoordinates directData).gram 137).dimension := by
  apply holo_shape_of_queries directData 137 2 14
    holo_representative_code137 (by decide)
  · rw [holo_signs_code137]
    decide
  · rw [holo_numbers_code137]
    decide
  · exact holo_gram_dimension002

def mixedNumbers137 : Array Nat := #[39, 171, 443, 712, 981, 1250, 1720, 2190, 107, 239, 2481, 2753, 2824, 2895, 2966, 3040, 3114, 2613, 2549, 2681, 3208, 3340, 3276, 3408, 3868, 4000, 3936, 4068]
def mixedSigns137 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code137 :
    (directData.mixedMaps[137]!.representative,
      directData.mixedMaps[137]!.pairNumbers,
      directData.mixedMaps[137]!.signs) =
        (2,mixedNumbers137,mixedSigns137) := by
  exact projection_of_list_query directData.mixedMaps 137
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers137,mixedSigns137) (by decide +kernel)

theorem mixed_representative_code137 : directData.mixedMaps[137]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers137 mixedSigns137 mixed_map_data_code137

theorem mixed_numbers_code137 : directData.mixedMaps[137]!.pairNumbers = mixedNumbers137 :=
  map_numbers_of_tuple _ 2 mixedNumbers137 mixedSigns137 mixed_map_data_code137

theorem mixed_signs_code137 : directData.mixedMaps[137]!.signs = mixedSigns137 :=
  map_signs_of_tuple _ 2 mixedNumbers137 mixedSigns137 mixed_map_data_code137

theorem mixed_dimension_code137 :
    ((mixedCoordinates directData).gram 137).dimension = 28 :=
  mixed_dimension_of_queries directData 137 2 28
    mixed_representative_code137 mixed_gram_dimension002

theorem mixed_shape_code137 :
    directData.mixedMaps[137]!.representative < 5 ∧
      directData.mixedMaps[137]!.signs.size = directData.mixedMaps[137]!.pairNumbers.size ∧
      directData.mixedMaps[137]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 137).dimension := by
  apply mixed_shape_of_queries directData 137 2 28
    mixed_representative_code137 (by decide)
  · rw [mixed_signs_code137]
    decide
  · rw [mixed_numbers_code137]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
