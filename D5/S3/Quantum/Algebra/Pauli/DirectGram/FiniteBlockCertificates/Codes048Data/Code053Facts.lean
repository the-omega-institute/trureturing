/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code053Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code053 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code053Facts.holo_dimension_code053
   digest: Exact holo_dimension_code053 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers053 : Array Nat := #[314, 1596, 1730, 1768, 1798, 1485, 1185, 1952, 2062]
def holoSigns053 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code053 :
    (directData.holoMaps[53]!.representative,
      directData.holoMaps[53]!.pairNumbers,
      directData.holoMaps[53]!.signs) =
        (3,holoNumbers053,holoSigns053) := by
  exact projection_of_list_query directData.holoMaps 53
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers053,holoSigns053) (by decide +kernel)

theorem holo_representative_code053 : directData.holoMaps[53]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers053 holoSigns053 holo_map_data_code053

theorem holo_numbers_code053 : directData.holoMaps[53]!.pairNumbers = holoNumbers053 :=
  map_numbers_of_tuple _ 3 holoNumbers053 holoSigns053 holo_map_data_code053

theorem holo_signs_code053 : directData.holoMaps[53]!.signs = holoSigns053 :=
  map_signs_of_tuple _ 3 holoNumbers053 holoSigns053 holo_map_data_code053

theorem holo_dimension_code053 :
    ((holoCoordinates directData).gram 53).dimension = 9 :=
  holo_dimension_of_queries directData 53 3 9
    holo_representative_code053 holo_gram_dimension003

theorem holo_shape_code053 :
    directData.holoMaps[53]!.representative < 5 ∧
      directData.holoMaps[53]!.signs.size = directData.holoMaps[53]!.pairNumbers.size ∧
      directData.holoMaps[53]!.pairNumbers.size =
        ((holoCoordinates directData).gram 53).dimension := by
  apply holo_shape_of_queries directData 53 3 9
    holo_representative_code053 (by decide)
  · rw [holo_signs_code053]
    decide
  · rw [holo_numbers_code053]
    decide
  · exact holo_gram_dimension003

def mixedNumbers053 : Array Nat := #[324, 2061, 2325, 2398, 2464, 1863, 1395, 3183, 3447, 3520, 3586, 3756, 3705, 3645, 2813, 3143, 4133, 4463]
def mixedSigns053 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code053 :
    (directData.mixedMaps[53]!.representative,
      directData.mixedMaps[53]!.pairNumbers,
      directData.mixedMaps[53]!.signs) =
        (3,mixedNumbers053,mixedSigns053) := by
  exact projection_of_list_query directData.mixedMaps 53
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers053,mixedSigns053) (by decide +kernel)

theorem mixed_representative_code053 : directData.mixedMaps[53]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers053 mixedSigns053 mixed_map_data_code053

theorem mixed_numbers_code053 : directData.mixedMaps[53]!.pairNumbers = mixedNumbers053 :=
  map_numbers_of_tuple _ 3 mixedNumbers053 mixedSigns053 mixed_map_data_code053

theorem mixed_signs_code053 : directData.mixedMaps[53]!.signs = mixedSigns053 :=
  map_signs_of_tuple _ 3 mixedNumbers053 mixedSigns053 mixed_map_data_code053

theorem mixed_dimension_code053 :
    ((mixedCoordinates directData).gram 53).dimension = 18 :=
  mixed_dimension_of_queries directData 53 3 18
    mixed_representative_code053 mixed_gram_dimension003

theorem mixed_shape_code053 :
    directData.mixedMaps[53]!.representative < 5 ∧
      directData.mixedMaps[53]!.signs.size = directData.mixedMaps[53]!.pairNumbers.size ∧
      directData.mixedMaps[53]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 53).dimension := by
  apply mixed_shape_of_queries directData 53 3 18
    mixed_representative_code053 (by decide)
  · rw [mixed_signs_code053]
    decide
  · rw [mixed_numbers_code053]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
