/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code055Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code055 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code055Facts.holo_dimension_code055
   digest: Exact holo_dimension_code055 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers055 : Array Nat := #[313, 1316, 1478, 1523, 1560, 1186, 1737, 1951, 2041]
def holoSigns055 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code055 :
    (directData.holoMaps[55]!.representative,
      directData.holoMaps[55]!.pairNumbers,
      directData.holoMaps[55]!.signs) =
        (3,holoNumbers055,holoSigns055) := by
  exact projection_of_list_query directData.holoMaps 55
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers055,holoSigns055) (by decide +kernel)

theorem holo_representative_code055 : directData.holoMaps[55]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers055 holoSigns055 holo_map_data_code055

theorem holo_numbers_code055 : directData.holoMaps[55]!.pairNumbers = holoNumbers055 :=
  map_numbers_of_tuple _ 3 holoNumbers055 holoSigns055 holo_map_data_code055

theorem holo_signs_code055 : directData.holoMaps[55]!.signs = holoSigns055 :=
  map_signs_of_tuple _ 3 holoNumbers055 holoSigns055 holo_map_data_code055

theorem holo_dimension_code055 :
    ((holoCoordinates directData).gram 55).dimension = 9 :=
  holo_dimension_of_queries directData 55 3 9
    holo_representative_code055 holo_gram_dimension003

theorem holo_shape_code055 :
    directData.holoMaps[55]!.representative < 5 ∧
      directData.holoMaps[55]!.signs.size = directData.holoMaps[55]!.pairNumbers.size ∧
      directData.holoMaps[55]!.pairNumbers.size =
        ((holoCoordinates directData).gram 55).dimension := by
  apply holo_shape_of_queries directData 55 3 9
    holo_representative_code055 (by decide)
  · rw [holo_signs_code055]
    decide
  · rw [holo_numbers_code055]
    decide
  · exact holo_gram_dimension003

def mixedNumbers055 : Array Nat := #[323, 1592, 1856, 1929, 1995, 1396, 2332, 3176, 3440, 3513, 3579, 3689, 3652, 3772, 2812, 3076, 4132, 4396]
def mixedSigns055 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code055 :
    (directData.mixedMaps[55]!.representative,
      directData.mixedMaps[55]!.pairNumbers,
      directData.mixedMaps[55]!.signs) =
        (3,mixedNumbers055,mixedSigns055) := by
  exact projection_of_list_query directData.mixedMaps 55
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers055,mixedSigns055) (by decide +kernel)

theorem mixed_representative_code055 : directData.mixedMaps[55]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers055 mixedSigns055 mixed_map_data_code055

theorem mixed_numbers_code055 : directData.mixedMaps[55]!.pairNumbers = mixedNumbers055 :=
  map_numbers_of_tuple _ 3 mixedNumbers055 mixedSigns055 mixed_map_data_code055

theorem mixed_signs_code055 : directData.mixedMaps[55]!.signs = mixedSigns055 :=
  map_signs_of_tuple _ 3 mixedNumbers055 mixedSigns055 mixed_map_data_code055

theorem mixed_dimension_code055 :
    ((mixedCoordinates directData).gram 55).dimension = 18 :=
  mixed_dimension_of_queries directData 55 3 18
    mixed_representative_code055 mixed_gram_dimension003

theorem mixed_shape_code055 :
    directData.mixedMaps[55]!.representative < 5 ∧
      directData.mixedMaps[55]!.signs.size = directData.mixedMaps[55]!.pairNumbers.size ∧
      directData.mixedMaps[55]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 55).dimension := by
  apply mixed_shape_of_queries directData 55 3 18
    mixed_representative_code055 (by decide)
  · rw [mixed_signs_code055]
    decide
  · rw [mixed_numbers_code055]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
