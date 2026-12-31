/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code048Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code048 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code048Facts.holo_dimension_code048
   digest: Exact holo_dimension_code048 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers048 : Array Nat := #[66, 1602, 1639, 1675, 1710, 1744, 1777, 1809, 1329, 1001, 2048, 1832, 2013, 2034]
def holoSigns048 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code048 :
    (directData.holoMaps[48]!.representative,
      directData.holoMaps[48]!.pairNumbers,
      directData.holoMaps[48]!.signs) =
        (2,holoNumbers048,holoSigns048) := by
  exact projection_of_list_query directData.holoMaps 48
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers048,holoSigns048) (by decide +kernel)

theorem holo_representative_code048 : directData.holoMaps[48]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers048 holoSigns048 holo_map_data_code048

theorem holo_numbers_code048 : directData.holoMaps[48]!.pairNumbers = holoNumbers048 :=
  map_numbers_of_tuple _ 2 holoNumbers048 holoSigns048 holo_map_data_code048

theorem holo_signs_code048 : directData.holoMaps[48]!.signs = holoSigns048 :=
  map_signs_of_tuple _ 2 holoNumbers048 holoSigns048 holo_map_data_code048

theorem holo_dimension_code048 :
    ((holoCoordinates directData).gram 48).dimension = 14 :=
  holo_dimension_of_queries directData 48 2 14
    holo_representative_code048 holo_gram_dimension002

theorem holo_shape_code048 :
    directData.holoMaps[48]!.representative < 5 ∧
      directData.holoMaps[48]!.signs.size = directData.holoMaps[48]!.pairNumbers.size ∧
      directData.holoMaps[48]!.pairNumbers.size =
        ((holoCoordinates directData).gram 48).dimension := by
  apply holo_shape_of_queries directData 48 2 14
    holo_representative_code048 (by decide)
  · rw [holo_signs_code048]
    decide
  · rw [holo_numbers_code048]
    decide
  · exact holo_gram_dimension002

def mixedNumbers048 : Array Nat := #[66, 2067, 2135, 2203, 2271, 2339, 2407, 2475, 1605, 1137, 3849, 3917, 3985, 4053, 4121, 4189, 4257, 4422, 4371, 4311, 3195, 3789, 3729, 3663, 2535, 3129, 3069, 3003]
def mixedSigns048 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code048 :
    (directData.mixedMaps[48]!.representative,
      directData.mixedMaps[48]!.pairNumbers,
      directData.mixedMaps[48]!.signs) =
        (2,mixedNumbers048,mixedSigns048) := by
  exact projection_of_list_query directData.mixedMaps 48
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers048,mixedSigns048) (by decide +kernel)

theorem mixed_representative_code048 : directData.mixedMaps[48]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers048 mixedSigns048 mixed_map_data_code048

theorem mixed_numbers_code048 : directData.mixedMaps[48]!.pairNumbers = mixedNumbers048 :=
  map_numbers_of_tuple _ 2 mixedNumbers048 mixedSigns048 mixed_map_data_code048

theorem mixed_signs_code048 : directData.mixedMaps[48]!.signs = mixedSigns048 :=
  map_signs_of_tuple _ 2 mixedNumbers048 mixedSigns048 mixed_map_data_code048

theorem mixed_dimension_code048 :
    ((mixedCoordinates directData).gram 48).dimension = 28 :=
  mixed_dimension_of_queries directData 48 2 28
    mixed_representative_code048 mixed_gram_dimension002

theorem mixed_shape_code048 :
    directData.mixedMaps[48]!.representative < 5 ∧
      directData.mixedMaps[48]!.signs.size = directData.mixedMaps[48]!.pairNumbers.size ∧
      directData.mixedMaps[48]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 48).dimension := by
  apply mixed_shape_of_queries directData 48 2 28
    mixed_representative_code048 (by decide)
  · rw [mixed_signs_code048]
    decide
  · rw [mixed_numbers_code048]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
