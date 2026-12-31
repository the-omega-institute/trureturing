/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code132Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code132 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code132Facts.holo_dimension_code132
   digest: Exact holo_dimension_code132 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers132 : Array Nat := #[7, 199, 1103, 1418, 1684, 1901, 2126, 2251, 136, 72, 515, 683, 628, 572]
def holoSigns132 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code132 :
    (directData.holoMaps[132]!.representative,
      directData.holoMaps[132]!.pairNumbers,
      directData.holoMaps[132]!.signs) =
        (2,holoNumbers132,holoSigns132) := by
  exact projection_of_list_query directData.holoMaps 132
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers132,holoSigns132) (by decide +kernel)

theorem holo_representative_code132 : directData.holoMaps[132]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers132 holoSigns132 holo_map_data_code132

theorem holo_numbers_code132 : directData.holoMaps[132]!.pairNumbers = holoNumbers132 :=
  map_numbers_of_tuple _ 2 holoNumbers132 holoSigns132 holo_map_data_code132

theorem holo_signs_code132 : directData.holoMaps[132]!.signs = holoSigns132 :=
  map_signs_of_tuple _ 2 holoNumbers132 holoSigns132 holo_map_data_code132

theorem holo_dimension_code132 :
    ((holoCoordinates directData).gram 132).dimension = 14 :=
  holo_dimension_of_queries directData 132 2 14
    holo_representative_code132 holo_gram_dimension002

theorem holo_shape_code132 :
    directData.holoMaps[132]!.representative < 5 ∧
      directData.holoMaps[132]!.signs.size = directData.holoMaps[132]!.pairNumbers.size ∧
      directData.holoMaps[132]!.pairNumbers.size =
        ((holoCoordinates directData).gram 132).dimension := by
  apply holo_shape_of_queries directData 132 2 14
    holo_representative_code132 (by decide)
  · rw [holo_signs_code132]
    decide
  · rw [holo_numbers_code132]
    decide
  · exact holo_gram_dimension002

def mixedNumbers132 : Array Nat := #[7, 205, 1293, 1769, 2245, 2721, 3401, 4081, 139, 73, 271, 1359, 1835, 2311, 2787, 3467, 4147, 469, 403, 337, 551, 749, 683, 617, 815, 1013, 947, 881]
def mixedSigns132 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code132 :
    (directData.mixedMaps[132]!.representative,
      directData.mixedMaps[132]!.pairNumbers,
      directData.mixedMaps[132]!.signs) =
        (2,mixedNumbers132,mixedSigns132) := by
  exact projection_of_list_query directData.mixedMaps 132
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers132,mixedSigns132) (by decide +kernel)

theorem mixed_representative_code132 : directData.mixedMaps[132]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers132 mixedSigns132 mixed_map_data_code132

theorem mixed_numbers_code132 : directData.mixedMaps[132]!.pairNumbers = mixedNumbers132 :=
  map_numbers_of_tuple _ 2 mixedNumbers132 mixedSigns132 mixed_map_data_code132

theorem mixed_signs_code132 : directData.mixedMaps[132]!.signs = mixedSigns132 :=
  map_signs_of_tuple _ 2 mixedNumbers132 mixedSigns132 mixed_map_data_code132

theorem mixed_dimension_code132 :
    ((mixedCoordinates directData).gram 132).dimension = 28 :=
  mixed_dimension_of_queries directData 132 2 28
    mixed_representative_code132 mixed_gram_dimension002

theorem mixed_shape_code132 :
    directData.mixedMaps[132]!.representative < 5 ∧
      directData.mixedMaps[132]!.signs.size = directData.mixedMaps[132]!.pairNumbers.size ∧
      directData.mixedMaps[132]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 132).dimension := by
  apply mixed_shape_of_queries directData 132 2 28
    mixed_representative_code132 (by decide)
  · rw [mixed_signs_code132]
    decide
  · rw [mixed_numbers_code132]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
