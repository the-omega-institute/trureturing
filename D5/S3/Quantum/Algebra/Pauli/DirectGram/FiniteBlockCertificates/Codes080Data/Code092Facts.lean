/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code092Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code092 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code092Facts.holo_dimension_code092
   digest: Exact holo_dimension_code092 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers092 : Array Nat := #[128, 558, 615, 675, 730, 383, 841, 1959, 1857]
def holoSigns092 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code092 :
    (directData.holoMaps[92]!.representative,
      directData.holoMaps[92]!.pairNumbers,
      directData.holoMaps[92]!.signs) =
        (3,holoNumbers092,holoSigns092) := by
  exact projection_of_list_query directData.holoMaps 92
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers092,holoSigns092) (by decide +kernel)

theorem holo_representative_code092 : directData.holoMaps[92]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers092 holoSigns092 holo_map_data_code092

theorem holo_numbers_code092 : directData.holoMaps[92]!.pairNumbers = holoNumbers092 :=
  map_numbers_of_tuple _ 3 holoNumbers092 holoSigns092 holo_map_data_code092

theorem holo_signs_code092 : directData.holoMaps[92]!.signs = holoSigns092 :=
  map_signs_of_tuple _ 3 holoNumbers092 holoSigns092 holo_map_data_code092

theorem holo_dimension_code092 :
    ((holoCoordinates directData).gram 92).dimension = 9 :=
  holo_dimension_of_queries directData 92 3 9
    holo_representative_code092 holo_gram_dimension003

theorem holo_shape_code092 :
    directData.holoMaps[92]!.representative < 5 ∧
      directData.holoMaps[92]!.signs.size = directData.holoMaps[92]!.pairNumbers.size ∧
      directData.holoMaps[92]!.pairNumbers.size =
        ((holoCoordinates directData).gram 92).dimension := by
  apply holo_shape_of_queries directData 92 3 9
    holo_representative_code092 (by decide)
  · rw [holo_signs_code092]
    decide
  · rw [holo_numbers_code092]
    decide
  · exact holo_gram_dimension003

def mixedNumbers092 : Array Nat := #[129, 594, 660, 730, 796, 398, 932, 3828, 3894, 3964, 4030, 4155, 4100, 4226, 3258, 3522, 2598, 2862]
def mixedSigns092 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code092 :
    (directData.mixedMaps[92]!.representative,
      directData.mixedMaps[92]!.pairNumbers,
      directData.mixedMaps[92]!.signs) =
        (3,mixedNumbers092,mixedSigns092) := by
  exact projection_of_list_query directData.mixedMaps 92
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers092,mixedSigns092) (by decide +kernel)

theorem mixed_representative_code092 : directData.mixedMaps[92]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers092 mixedSigns092 mixed_map_data_code092

theorem mixed_numbers_code092 : directData.mixedMaps[92]!.pairNumbers = mixedNumbers092 :=
  map_numbers_of_tuple _ 3 mixedNumbers092 mixedSigns092 mixed_map_data_code092

theorem mixed_signs_code092 : directData.mixedMaps[92]!.signs = mixedSigns092 :=
  map_signs_of_tuple _ 3 mixedNumbers092 mixedSigns092 mixed_map_data_code092

theorem mixed_dimension_code092 :
    ((mixedCoordinates directData).gram 92).dimension = 18 :=
  mixed_dimension_of_queries directData 92 3 18
    mixed_representative_code092 mixed_gram_dimension003

theorem mixed_shape_code092 :
    directData.mixedMaps[92]!.representative < 5 ∧
      directData.mixedMaps[92]!.signs.size = directData.mixedMaps[92]!.pairNumbers.size ∧
      directData.mixedMaps[92]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 92).dimension := by
  apply mixed_shape_of_queries directData 92 3 18
    mixed_representative_code092 (by decide)
  · rw [mixed_signs_code092]
    decide
  · rw [mixed_numbers_code092]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
