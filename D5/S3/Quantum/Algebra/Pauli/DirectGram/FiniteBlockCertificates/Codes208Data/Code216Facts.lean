/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code216Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code216 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code216Facts.holo_dimension_code216
   digest: Exact holo_dimension_code216 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers216 : Array Nat := #[194, 785, 890, 840, 943, 676, 443, 1984, 1886]
def holoSigns216 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code216 :
    (directData.holoMaps[216]!.representative,
      directData.holoMaps[216]!.pairNumbers,
      directData.holoMaps[216]!.signs) =
        (3,holoNumbers216,holoSigns216) := by
  exact projection_of_list_query directData.holoMaps 216
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers216,holoSigns216) (by decide +kernel)

theorem holo_representative_code216 : directData.holoMaps[216]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers216 holoSigns216 holo_map_data_code216

theorem holo_numbers_code216 : directData.holoMaps[216]!.pairNumbers = holoNumbers216 :=
  map_numbers_of_tuple _ 3 holoNumbers216 holoSigns216 holo_map_data_code216

theorem holo_signs_code216 : directData.holoMaps[216]!.signs = holoSigns216 :=
  map_signs_of_tuple _ 3 holoNumbers216 holoSigns216 holo_map_data_code216

theorem holo_dimension_code216 :
    ((holoCoordinates directData).gram 216).dimension = 9 :=
  holo_dimension_of_queries directData 216 3 9
    holo_representative_code216 holo_gram_dimension003

theorem holo_shape_code216 :
    directData.holoMaps[216]!.representative < 5 ∧
      directData.holoMaps[216]!.signs.size = directData.holoMaps[216]!.pairNumbers.size ∧
      directData.holoMaps[216]!.pairNumbers.size =
        ((holoCoordinates directData).gram 216).dimension := by
  apply holo_shape_of_queries directData 216 3 9
    holo_representative_code216 (by decide)
  · rw [holo_signs_code216]
    decide
  · rw [holo_numbers_code216]
    decide
  · exact holo_gram_dimension003

def mixedNumbers216 : Array Nat := #[197, 863, 995, 931, 1063, 731, 464, 3833, 3965, 3901, 4033, 4223, 4160, 4097, 3326, 3590, 2666, 2930]
def mixedSigns216 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code216 :
    (directData.mixedMaps[216]!.representative,
      directData.mixedMaps[216]!.pairNumbers,
      directData.mixedMaps[216]!.signs) =
        (3,mixedNumbers216,mixedSigns216) := by
  exact projection_of_list_query directData.mixedMaps 216
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers216,mixedSigns216) (by decide +kernel)

theorem mixed_representative_code216 : directData.mixedMaps[216]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers216 mixedSigns216 mixed_map_data_code216

theorem mixed_numbers_code216 : directData.mixedMaps[216]!.pairNumbers = mixedNumbers216 :=
  map_numbers_of_tuple _ 3 mixedNumbers216 mixedSigns216 mixed_map_data_code216

theorem mixed_signs_code216 : directData.mixedMaps[216]!.signs = mixedSigns216 :=
  map_signs_of_tuple _ 3 mixedNumbers216 mixedSigns216 mixed_map_data_code216

theorem mixed_dimension_code216 :
    ((mixedCoordinates directData).gram 216).dimension = 18 :=
  mixed_dimension_of_queries directData 216 3 18
    mixed_representative_code216 mixed_gram_dimension003

theorem mixed_shape_code216 :
    directData.mixedMaps[216]!.representative < 5 ∧
      directData.mixedMaps[216]!.signs.size = directData.mixedMaps[216]!.pairNumbers.size ∧
      directData.mixedMaps[216]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 216).dimension := by
  apply mixed_shape_of_queries directData 216 3 18
    mixed_representative_code216 (by decide)
  · rw [mixed_signs_code216]
    decide
  · rw [mixed_numbers_code216]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
