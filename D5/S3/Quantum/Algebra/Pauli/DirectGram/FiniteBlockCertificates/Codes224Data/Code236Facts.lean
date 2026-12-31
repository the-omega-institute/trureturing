/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code236Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code236 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code236Facts.holo_dimension_code236
   digest: Exact holo_dimension_code236 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers236 : Array Nat := #[166, 532, 645, 591, 702, 417, 867, 1201, 1063]
def holoSigns236 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code236 :
    (directData.holoMaps[236]!.representative,
      directData.holoMaps[236]!.pairNumbers,
      directData.holoMaps[236]!.signs) =
        (3,holoNumbers236,holoSigns236) := by
  exact projection_of_list_query directData.holoMaps 236
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers236,holoSigns236) (by decide +kernel)

theorem holo_representative_code236 : directData.holoMaps[236]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers236 holoSigns236 holo_map_data_code236

theorem holo_numbers_code236 : directData.holoMaps[236]!.pairNumbers = holoNumbers236 :=
  map_numbers_of_tuple _ 3 holoNumbers236 holoSigns236 holo_map_data_code236

theorem holo_signs_code236 : directData.holoMaps[236]!.signs = holoSigns236 :=
  map_signs_of_tuple _ 3 holoNumbers236 holoSigns236 holo_map_data_code236

theorem holo_dimension_code236 :
    ((holoCoordinates directData).gram 236).dimension = 9 :=
  holo_dimension_of_queries directData 236 3 9
    holo_representative_code236 holo_gram_dimension003

theorem holo_shape_code236 :
    directData.holoMaps[236]!.representative < 5 ∧
      directData.holoMaps[236]!.signs.size = directData.holoMaps[236]!.pairNumbers.size ∧
      directData.holoMaps[236]!.pairNumbers.size =
        ((holoCoordinates directData).gram 236).dimension := by
  apply holo_shape_of_queries directData 236 3 9
    holo_representative_code236 (by decide)
  · rw [holo_signs_code236]
    decide
  · rw [holo_numbers_code236]
    decide
  · exact holo_gram_dimension003

def mixedNumbers236 : Array Nat := #[169, 568, 700, 636, 768, 438, 972, 2020, 2152, 2088, 2220, 2347, 2292, 2418, 1696, 1894, 1234, 1432]
def mixedSigns236 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code236 :
    (directData.mixedMaps[236]!.representative,
      directData.mixedMaps[236]!.pairNumbers,
      directData.mixedMaps[236]!.signs) =
        (3,mixedNumbers236,mixedSigns236) := by
  exact projection_of_list_query directData.mixedMaps 236
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers236,mixedSigns236) (by decide +kernel)

theorem mixed_representative_code236 : directData.mixedMaps[236]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers236 mixedSigns236 mixed_map_data_code236

theorem mixed_numbers_code236 : directData.mixedMaps[236]!.pairNumbers = mixedNumbers236 :=
  map_numbers_of_tuple _ 3 mixedNumbers236 mixedSigns236 mixed_map_data_code236

theorem mixed_signs_code236 : directData.mixedMaps[236]!.signs = mixedSigns236 :=
  map_signs_of_tuple _ 3 mixedNumbers236 mixedSigns236 mixed_map_data_code236

theorem mixed_dimension_code236 :
    ((mixedCoordinates directData).gram 236).dimension = 18 :=
  mixed_dimension_of_queries directData 236 3 18
    mixed_representative_code236 mixed_gram_dimension003

theorem mixed_shape_code236 :
    directData.mixedMaps[236]!.representative < 5 ∧
      directData.mixedMaps[236]!.signs.size = directData.mixedMaps[236]!.pairNumbers.size ∧
      directData.mixedMaps[236]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 236).dimension := by
  apply mixed_shape_of_queries directData 236 3 18
    mixed_representative_code236 (by decide)
  · rw [mixed_signs_code236]
    decide
  · rw [mixed_numbers_code236]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
