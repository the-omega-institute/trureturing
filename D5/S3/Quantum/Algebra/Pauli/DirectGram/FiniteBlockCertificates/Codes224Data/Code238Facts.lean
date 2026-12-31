/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code238Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code238 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code238Facts.holo_dimension_code238
   digest: Exact holo_dimension_code238 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers238 : Array Nat := #[159, 525, 638, 584, 695, 410, 860, 1070, 1208]
def holoSigns238 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code238 :
    (directData.holoMaps[238]!.representative,
      directData.holoMaps[238]!.pairNumbers,
      directData.holoMaps[238]!.signs) =
        (3,holoNumbers238,holoSigns238) := by
  exact projection_of_list_query directData.holoMaps 238
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers238,holoSigns238) (by decide +kernel)

theorem holo_representative_code238 : directData.holoMaps[238]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers238 holoSigns238 holo_map_data_code238

theorem holo_numbers_code238 : directData.holoMaps[238]!.pairNumbers = holoNumbers238 :=
  map_numbers_of_tuple _ 3 holoNumbers238 holoSigns238 holo_map_data_code238

theorem holo_signs_code238 : directData.holoMaps[238]!.signs = holoSigns238 :=
  map_signs_of_tuple _ 3 holoNumbers238 holoSigns238 holo_map_data_code238

theorem holo_dimension_code238 :
    ((holoCoordinates directData).gram 238).dimension = 9 :=
  holo_dimension_of_queries directData 238 3 9
    holo_representative_code238 holo_gram_dimension003

theorem holo_shape_code238 :
    directData.holoMaps[238]!.representative < 5 ∧
      directData.holoMaps[238]!.signs.size = directData.holoMaps[238]!.pairNumbers.size ∧
      directData.holoMaps[238]!.pairNumbers.size =
        ((holoCoordinates directData).gram 238).dimension := by
  apply holo_shape_of_queries directData 238 3 9
    holo_representative_code238 (by decide)
  · rw [holo_signs_code238]
    decide
  · rw [holo_numbers_code238]
    decide
  · exact holo_gram_dimension003

def mixedNumbers238 : Array Nat := #[162, 561, 693, 629, 761, 431, 965, 1551, 1683, 1619, 1751, 1878, 1823, 1949, 1241, 1439, 2165, 2363]
def mixedSigns238 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code238 :
    (directData.mixedMaps[238]!.representative,
      directData.mixedMaps[238]!.pairNumbers,
      directData.mixedMaps[238]!.signs) =
        (3,mixedNumbers238,mixedSigns238) := by
  exact projection_of_list_query directData.mixedMaps 238
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers238,mixedSigns238) (by decide +kernel)

theorem mixed_representative_code238 : directData.mixedMaps[238]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers238 mixedSigns238 mixed_map_data_code238

theorem mixed_numbers_code238 : directData.mixedMaps[238]!.pairNumbers = mixedNumbers238 :=
  map_numbers_of_tuple _ 3 mixedNumbers238 mixedSigns238 mixed_map_data_code238

theorem mixed_signs_code238 : directData.mixedMaps[238]!.signs = mixedSigns238 :=
  map_signs_of_tuple _ 3 mixedNumbers238 mixedSigns238 mixed_map_data_code238

theorem mixed_dimension_code238 :
    ((mixedCoordinates directData).gram 238).dimension = 18 :=
  mixed_dimension_of_queries directData 238 3 18
    mixed_representative_code238 mixed_gram_dimension003

theorem mixed_shape_code238 :
    directData.mixedMaps[238]!.representative < 5 ∧
      directData.mixedMaps[238]!.signs.size = directData.mixedMaps[238]!.pairNumbers.size ∧
      directData.mixedMaps[238]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 238).dimension := by
  apply mixed_shape_of_queries directData 238 3 18
    mixed_representative_code238 (by decide)
  · rw [mixed_signs_code238]
    decide
  · rw [mixed_numbers_code238]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
