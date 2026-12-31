/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code144Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code144 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code144Facts.holo_dimension_code144
   digest: Exact holo_dimension_code144 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers144 : Array Nat := #[60, 252, 502, 733, 948, 1147, 1456, 1716, 189, 125, 1907, 1826, 1854, 1881]
def holoSigns144 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code144 :
    (directData.holoMaps[144]!.representative,
      directData.holoMaps[144]!.pairNumbers,
      directData.holoMaps[144]!.signs) =
        (2,holoNumbers144,holoSigns144) := by
  exact projection_of_list_query directData.holoMaps 144
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers144,holoSigns144) (by decide +kernel)

theorem holo_representative_code144 : directData.holoMaps[144]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers144 holoSigns144 holo_map_data_code144

theorem holo_numbers_code144 : directData.holoMaps[144]!.pairNumbers = holoNumbers144 :=
  map_numbers_of_tuple _ 2 holoNumbers144 holoSigns144 holo_map_data_code144

theorem holo_signs_code144 : directData.holoMaps[144]!.signs = holoSigns144 :=
  map_signs_of_tuple _ 2 holoNumbers144 holoSigns144 holo_map_data_code144

theorem holo_dimension_code144 :
    ((holoCoordinates directData).gram 144).dimension = 14 :=
  holo_dimension_of_queries directData 144 2 14
    holo_representative_code144 holo_gram_dimension002

theorem holo_shape_code144 :
    directData.holoMaps[144]!.representative < 5 ∧
      directData.holoMaps[144]!.signs.size = directData.holoMaps[144]!.pairNumbers.size ∧
      directData.holoMaps[144]!.pairNumbers.size =
        ((holoCoordinates directData).gram 144).dimension := by
  apply holo_shape_of_queries directData 144 2 14
    holo_representative_code144 (by decide)
  · rw [holo_signs_code144]
    decide
  · rw [holo_numbers_code144]
    decide
  · exact holo_gram_dimension002

def mixedNumbers144 : Array Nat := #[60, 258, 530, 799, 1068, 1337, 1807, 2277, 192, 126, 3822, 4094, 4165, 4236, 4307, 4381, 4455, 4020, 3954, 3888, 3189, 3387, 3321, 3255, 2529, 2727, 2661, 2595]
def mixedSigns144 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code144 :
    (directData.mixedMaps[144]!.representative,
      directData.mixedMaps[144]!.pairNumbers,
      directData.mixedMaps[144]!.signs) =
        (2,mixedNumbers144,mixedSigns144) := by
  exact projection_of_list_query directData.mixedMaps 144
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers144,mixedSigns144) (by decide +kernel)

theorem mixed_representative_code144 : directData.mixedMaps[144]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers144 mixedSigns144 mixed_map_data_code144

theorem mixed_numbers_code144 : directData.mixedMaps[144]!.pairNumbers = mixedNumbers144 :=
  map_numbers_of_tuple _ 2 mixedNumbers144 mixedSigns144 mixed_map_data_code144

theorem mixed_signs_code144 : directData.mixedMaps[144]!.signs = mixedSigns144 :=
  map_signs_of_tuple _ 2 mixedNumbers144 mixedSigns144 mixed_map_data_code144

theorem mixed_dimension_code144 :
    ((mixedCoordinates directData).gram 144).dimension = 28 :=
  mixed_dimension_of_queries directData 144 2 28
    mixed_representative_code144 mixed_gram_dimension002

theorem mixed_shape_code144 :
    directData.mixedMaps[144]!.representative < 5 ∧
      directData.mixedMaps[144]!.signs.size = directData.mixedMaps[144]!.pairNumbers.size ∧
      directData.mixedMaps[144]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 144).dimension := by
  apply mixed_shape_of_queries directData 144 2 28
    mixed_representative_code144 (by decide)
  · rw [mixed_signs_code144]
    decide
  · rw [mixed_numbers_code144]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
