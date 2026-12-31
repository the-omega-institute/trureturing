/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code160Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code160 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code160Facts.holo_dimension_code160
   digest: Exact holo_dimension_code160 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers160 : Array Nat := #[33, 225, 475, 706, 921, 1906, 2131, 2256, 162, 98, 1106, 962, 1011, 1059]
def holoSigns160 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code160 :
    (directData.holoMaps[160]!.representative,
      directData.holoMaps[160]!.pairNumbers,
      directData.holoMaps[160]!.signs) =
        (2,holoNumbers160,holoSigns160) := by
  exact projection_of_list_query directData.holoMaps 160
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers160,holoSigns160) (by decide +kernel)

theorem holo_representative_code160 : directData.holoMaps[160]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers160 holoSigns160 holo_map_data_code160

theorem holo_numbers_code160 : directData.holoMaps[160]!.pairNumbers = holoNumbers160 :=
  map_numbers_of_tuple _ 2 holoNumbers160 holoSigns160 holo_map_data_code160

theorem holo_signs_code160 : directData.holoMaps[160]!.signs = holoSigns160 :=
  map_signs_of_tuple _ 2 holoNumbers160 holoSigns160 holo_map_data_code160

theorem holo_dimension_code160 :
    ((holoCoordinates directData).gram 160).dimension = 14 :=
  holo_dimension_of_queries directData 160 2 14
    holo_representative_code160 holo_gram_dimension002

theorem holo_shape_code160 :
    directData.holoMaps[160]!.representative < 5 ∧
      directData.holoMaps[160]!.signs.size = directData.holoMaps[160]!.pairNumbers.size ∧
      directData.holoMaps[160]!.pairNumbers.size =
        ((holoCoordinates directData).gram 160).dimension := by
  apply holo_shape_of_queries directData 160 2 14
    holo_representative_code160 (by decide)
  · rw [holo_signs_code160]
    decide
  · rw [holo_numbers_code160]
    decide
  · exact holo_gram_dimension002

def mixedNumbers160 : Array Nat := #[33, 231, 503, 772, 1041, 2726, 3406, 4086, 165, 99, 2013, 2285, 2356, 2427, 3122, 3802, 4482, 2211, 2145, 2079, 1560, 1758, 1692, 1626, 1098, 1296, 1230, 1164]
def mixedSigns160 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code160 :
    (directData.mixedMaps[160]!.representative,
      directData.mixedMaps[160]!.pairNumbers,
      directData.mixedMaps[160]!.signs) =
        (2,mixedNumbers160,mixedSigns160) := by
  exact projection_of_list_query directData.mixedMaps 160
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers160,mixedSigns160) (by decide +kernel)

theorem mixed_representative_code160 : directData.mixedMaps[160]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers160 mixedSigns160 mixed_map_data_code160

theorem mixed_numbers_code160 : directData.mixedMaps[160]!.pairNumbers = mixedNumbers160 :=
  map_numbers_of_tuple _ 2 mixedNumbers160 mixedSigns160 mixed_map_data_code160

theorem mixed_signs_code160 : directData.mixedMaps[160]!.signs = mixedSigns160 :=
  map_signs_of_tuple _ 2 mixedNumbers160 mixedSigns160 mixed_map_data_code160

theorem mixed_dimension_code160 :
    ((mixedCoordinates directData).gram 160).dimension = 28 :=
  mixed_dimension_of_queries directData 160 2 28
    mixed_representative_code160 mixed_gram_dimension002

theorem mixed_shape_code160 :
    directData.mixedMaps[160]!.representative < 5 ∧
      directData.mixedMaps[160]!.signs.size = directData.mixedMaps[160]!.pairNumbers.size ∧
      directData.mixedMaps[160]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 160).dimension := by
  apply mixed_shape_of_queries directData 160 2 28
    mixed_representative_code160 (by decide)
  · rw [mixed_signs_code160]
    decide
  · rw [mixed_numbers_code160]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
