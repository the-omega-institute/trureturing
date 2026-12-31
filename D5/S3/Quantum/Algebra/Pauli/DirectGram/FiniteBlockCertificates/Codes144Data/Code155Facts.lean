/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code155Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code155 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code155Facts.holo_dimension_code155
   digest: Exact holo_dimension_code155 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers155 : Array Nat := #[185, 985, 1082, 1036, 1131, 1406, 1671, 1897, 2017]
def holoSigns155 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code155 :
    (directData.holoMaps[155]!.representative,
      directData.holoMaps[155]!.pairNumbers,
      directData.holoMaps[155]!.signs) =
        (3,holoNumbers155,holoSigns155) := by
  exact projection_of_list_query directData.holoMaps 155
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers155,holoSigns155) (by decide +kernel)

theorem holo_representative_code155 : directData.holoMaps[155]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers155 holoSigns155 holo_map_data_code155

theorem holo_numbers_code155 : directData.holoMaps[155]!.pairNumbers = holoNumbers155 :=
  map_numbers_of_tuple _ 3 holoNumbers155 holoSigns155 holo_map_data_code155

theorem holo_signs_code155 : directData.holoMaps[155]!.signs = holoSigns155 :=
  map_signs_of_tuple _ 3 holoNumbers155 holoSigns155 holo_map_data_code155

theorem holo_dimension_code155 :
    ((holoCoordinates directData).gram 155).dimension = 9 :=
  holo_dimension_of_queries directData 155 3 9
    holo_representative_code155 holo_gram_dimension003

theorem holo_shape_code155 :
    directData.holoMaps[155]!.representative < 5 ∧
      directData.holoMaps[155]!.signs.size = directData.holoMaps[155]!.pairNumbers.size ∧
      directData.holoMaps[155]!.pairNumbers.size =
        ((holoCoordinates directData).gram 155).dimension := by
  apply holo_shape_of_queries directData 155 3 9
    holo_representative_code155 (by decide)
  · rw [holo_signs_code155]
    decide
  · rw [holo_numbers_code155]
    decide
  · exact holo_gram_dimension003

def mixedNumbers155 : Array Nat := #[188, 1121, 1253, 1189, 1321, 1731, 2199, 3167, 3299, 3235, 3367, 3620, 3717, 3777, 2677, 3007, 3997, 4327]
def mixedSigns155 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code155 :
    (directData.mixedMaps[155]!.representative,
      directData.mixedMaps[155]!.pairNumbers,
      directData.mixedMaps[155]!.signs) =
        (3,mixedNumbers155,mixedSigns155) := by
  exact projection_of_list_query directData.mixedMaps 155
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers155,mixedSigns155) (by decide +kernel)

theorem mixed_representative_code155 : directData.mixedMaps[155]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers155 mixedSigns155 mixed_map_data_code155

theorem mixed_numbers_code155 : directData.mixedMaps[155]!.pairNumbers = mixedNumbers155 :=
  map_numbers_of_tuple _ 3 mixedNumbers155 mixedSigns155 mixed_map_data_code155

theorem mixed_signs_code155 : directData.mixedMaps[155]!.signs = mixedSigns155 :=
  map_signs_of_tuple _ 3 mixedNumbers155 mixedSigns155 mixed_map_data_code155

theorem mixed_dimension_code155 :
    ((mixedCoordinates directData).gram 155).dimension = 18 :=
  mixed_dimension_of_queries directData 155 3 18
    mixed_representative_code155 mixed_gram_dimension003

theorem mixed_shape_code155 :
    directData.mixedMaps[155]!.representative < 5 ∧
      directData.mixedMaps[155]!.signs.size = directData.mixedMaps[155]!.pairNumbers.size ∧
      directData.mixedMaps[155]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 155).dimension := by
  apply mixed_shape_of_queries directData 155 3 18
    mixed_representative_code155 (by decide)
  · rw [mixed_signs_code155]
    decide
  · rw [mixed_numbers_code155]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
