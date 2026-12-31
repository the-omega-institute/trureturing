/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code145Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code145 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code145Facts.holo_dimension_code145
   digest: Exact holo_dimension_code145 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers145 : Array Nat := #[50, 242, 492, 723, 938, 1137, 1446, 1706, 179, 115, 1836, 1917, 1891, 1864]
def holoSigns145 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code145 :
    (directData.holoMaps[145]!.representative,
      directData.holoMaps[145]!.pairNumbers,
      directData.holoMaps[145]!.signs) =
        (2,holoNumbers145,holoSigns145) := by
  exact projection_of_list_query directData.holoMaps 145
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers145,holoSigns145) (by decide +kernel)

theorem holo_representative_code145 : directData.holoMaps[145]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers145 holoSigns145 holo_map_data_code145

theorem holo_numbers_code145 : directData.holoMaps[145]!.pairNumbers = holoNumbers145 :=
  map_numbers_of_tuple _ 2 holoNumbers145 holoSigns145 holo_map_data_code145

theorem holo_signs_code145 : directData.holoMaps[145]!.signs = holoSigns145 :=
  map_signs_of_tuple _ 2 holoNumbers145 holoSigns145 holo_map_data_code145

theorem holo_dimension_code145 :
    ((holoCoordinates directData).gram 145).dimension = 14 :=
  holo_dimension_of_queries directData 145 2 14
    holo_representative_code145 holo_gram_dimension002

theorem holo_shape_code145 :
    directData.holoMaps[145]!.representative < 5 ∧
      directData.holoMaps[145]!.signs.size = directData.holoMaps[145]!.pairNumbers.size ∧
      directData.holoMaps[145]!.pairNumbers.size =
        ((holoCoordinates directData).gram 145).dimension := by
  apply holo_shape_of_queries directData 145 2 14
    holo_representative_code145 (by decide)
  · rw [holo_signs_code145]
    decide
  · rw [holo_numbers_code145]
    decide
  · exact holo_gram_dimension002

def mixedNumbers145 : Array Nat := #[50, 248, 520, 789, 1058, 1327, 1797, 2267, 182, 116, 3152, 3424, 3495, 3566, 3637, 3711, 3785, 3350, 3284, 3218, 2539, 2737, 2671, 2605, 3859, 4057, 3991, 3925]
def mixedSigns145 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code145 :
    (directData.mixedMaps[145]!.representative,
      directData.mixedMaps[145]!.pairNumbers,
      directData.mixedMaps[145]!.signs) =
        (2,mixedNumbers145,mixedSigns145) := by
  exact projection_of_list_query directData.mixedMaps 145
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers145,mixedSigns145) (by decide +kernel)

theorem mixed_representative_code145 : directData.mixedMaps[145]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers145 mixedSigns145 mixed_map_data_code145

theorem mixed_numbers_code145 : directData.mixedMaps[145]!.pairNumbers = mixedNumbers145 :=
  map_numbers_of_tuple _ 2 mixedNumbers145 mixedSigns145 mixed_map_data_code145

theorem mixed_signs_code145 : directData.mixedMaps[145]!.signs = mixedSigns145 :=
  map_signs_of_tuple _ 2 mixedNumbers145 mixedSigns145 mixed_map_data_code145

theorem mixed_dimension_code145 :
    ((mixedCoordinates directData).gram 145).dimension = 28 :=
  mixed_dimension_of_queries directData 145 2 28
    mixed_representative_code145 mixed_gram_dimension002

theorem mixed_shape_code145 :
    directData.mixedMaps[145]!.representative < 5 ∧
      directData.mixedMaps[145]!.signs.size = directData.mixedMaps[145]!.pairNumbers.size ∧
      directData.mixedMaps[145]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 145).dimension := by
  apply mixed_shape_of_queries directData 145 2 28
    mixed_representative_code145 (by decide)
  · rw [mixed_signs_code145]
    decide
  · rw [mixed_numbers_code145]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
