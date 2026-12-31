/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code148Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code148 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code148Facts.holo_dimension_code148
   digest: Exact holo_dimension_code148 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers148 : Array Nat := #[256, 318, 498, 439, 379, 734, 947, 1936, 1911]
def holoSigns148 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code148 :
    (directData.holoMaps[148]!.representative,
      directData.holoMaps[148]!.pairNumbers,
      directData.holoMaps[148]!.signs) =
        (3,holoNumbers148,holoSigns148) := by
  exact projection_of_list_query directData.holoMaps 148
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers148,holoSigns148) (by decide +kernel)

theorem holo_representative_code148 : directData.holoMaps[148]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers148 holoSigns148 holo_map_data_code148

theorem holo_numbers_code148 : directData.holoMaps[148]!.pairNumbers = holoNumbers148 :=
  map_numbers_of_tuple _ 3 holoNumbers148 holoSigns148 holo_map_data_code148

theorem holo_signs_code148 : directData.holoMaps[148]!.signs = holoSigns148 :=
  map_signs_of_tuple _ 3 holoNumbers148 holoSigns148 holo_map_data_code148

theorem holo_dimension_code148 :
    ((holoCoordinates directData).gram 148).dimension = 9 :=
  holo_dimension_of_queries directData 148 3 9
    holo_representative_code148 holo_gram_dimension003

theorem holo_shape_code148 :
    directData.holoMaps[148]!.representative < 5 ∧
      directData.holoMaps[148]!.signs.size = directData.holoMaps[148]!.pairNumbers.size ∧
      directData.holoMaps[148]!.pairNumbers.size =
        ((holoCoordinates directData).gram 148).dimension := by
  apply holo_shape_of_queries directData 148 3 9
    holo_representative_code148 (by decide)
  · rw [holo_signs_code148]
    decide
  · rw [holo_numbers_code148]
    decide
  · exact holo_gram_dimension003

def mixedNumbers148 : Array Nat := #[262, 328, 526, 460, 394, 800, 1067, 3826, 4024, 3958, 3892, 4090, 4169, 4232, 3391, 3457, 2731, 2797]
def mixedSigns148 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code148 :
    (directData.mixedMaps[148]!.representative,
      directData.mixedMaps[148]!.pairNumbers,
      directData.mixedMaps[148]!.signs) =
        (3,mixedNumbers148,mixedSigns148) := by
  exact projection_of_list_query directData.mixedMaps 148
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers148,mixedSigns148) (by decide +kernel)

theorem mixed_representative_code148 : directData.mixedMaps[148]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers148 mixedSigns148 mixed_map_data_code148

theorem mixed_numbers_code148 : directData.mixedMaps[148]!.pairNumbers = mixedNumbers148 :=
  map_numbers_of_tuple _ 3 mixedNumbers148 mixedSigns148 mixed_map_data_code148

theorem mixed_signs_code148 : directData.mixedMaps[148]!.signs = mixedSigns148 :=
  map_signs_of_tuple _ 3 mixedNumbers148 mixedSigns148 mixed_map_data_code148

theorem mixed_dimension_code148 :
    ((mixedCoordinates directData).gram 148).dimension = 18 :=
  mixed_dimension_of_queries directData 148 3 18
    mixed_representative_code148 mixed_gram_dimension003

theorem mixed_shape_code148 :
    directData.mixedMaps[148]!.representative < 5 ∧
      directData.mixedMaps[148]!.signs.size = directData.mixedMaps[148]!.pairNumbers.size ∧
      directData.mixedMaps[148]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 148).dimension := by
  apply mixed_shape_of_queries directData 148 3 18
    mixed_representative_code148 (by decide)
  · rw [mixed_signs_code148]
    decide
  · rw [mixed_numbers_code148]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
