/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code065Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code065 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code065Facts.holo_dimension_code065
   digest: Exact holo_dimension_code065 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers065 : Array Nat := #[43, 763, 818, 872, 925, 1265, 1553, 1792, 541, 300, 2084, 2177, 2167, 2153]
def holoSigns065 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code065 :
    (directData.holoMaps[65]!.representative,
      directData.holoMaps[65]!.pairNumbers,
      directData.holoMaps[65]!.signs) =
        (2,holoNumbers065,holoSigns065) := by
  exact projection_of_list_query directData.holoMaps 65
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers065,holoSigns065) (by decide +kernel)

theorem holo_representative_code065 : directData.holoMaps[65]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers065 holoSigns065 holo_map_data_code065

theorem holo_numbers_code065 : directData.holoMaps[65]!.pairNumbers = holoNumbers065 :=
  map_numbers_of_tuple _ 2 holoNumbers065 holoSigns065 holo_map_data_code065

theorem holo_signs_code065 : directData.holoMaps[65]!.signs = holoSigns065 :=
  map_signs_of_tuple _ 2 holoNumbers065 holoSigns065 holo_map_data_code065

theorem holo_dimension_code065 :
    ((holoCoordinates directData).gram 65).dimension = 14 :=
  holo_dimension_of_queries directData 65 2 14
    holo_representative_code065 holo_gram_dimension002

theorem holo_shape_code065 :
    directData.holoMaps[65]!.representative < 5 ∧
      directData.holoMaps[65]!.signs.size = directData.holoMaps[65]!.pairNumbers.size ∧
      directData.holoMaps[65]!.pairNumbers.size =
        ((holoCoordinates directData).gram 65).dimension := by
  apply holo_shape_of_queries directData 65 2 14
    holo_representative_code065 (by decide)
  · rw [holo_signs_code065]
    decide
  · rw [holo_numbers_code065]
    decide
  · exact holo_gram_dimension002

def mixedNumbers065 : Array Nat := #[43, 841, 909, 977, 1045, 1518, 1988, 2458, 577, 310, 2491, 2559, 2627, 2695, 2970, 3044, 3118, 2881, 2818, 2755, 3212, 3608, 3545, 3479, 3872, 4268, 4205, 4139]
def mixedSigns065 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code065 :
    (directData.mixedMaps[65]!.representative,
      directData.mixedMaps[65]!.pairNumbers,
      directData.mixedMaps[65]!.signs) =
        (2,mixedNumbers065,mixedSigns065) := by
  exact projection_of_list_query directData.mixedMaps 65
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers065,mixedSigns065) (by decide +kernel)

theorem mixed_representative_code065 : directData.mixedMaps[65]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers065 mixedSigns065 mixed_map_data_code065

theorem mixed_numbers_code065 : directData.mixedMaps[65]!.pairNumbers = mixedNumbers065 :=
  map_numbers_of_tuple _ 2 mixedNumbers065 mixedSigns065 mixed_map_data_code065

theorem mixed_signs_code065 : directData.mixedMaps[65]!.signs = mixedSigns065 :=
  map_signs_of_tuple _ 2 mixedNumbers065 mixedSigns065 mixed_map_data_code065

theorem mixed_dimension_code065 :
    ((mixedCoordinates directData).gram 65).dimension = 28 :=
  mixed_dimension_of_queries directData 65 2 28
    mixed_representative_code065 mixed_gram_dimension002

theorem mixed_shape_code065 :
    directData.mixedMaps[65]!.representative < 5 ∧
      directData.mixedMaps[65]!.signs.size = directData.mixedMaps[65]!.pairNumbers.size ∧
      directData.mixedMaps[65]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 65).dimension := by
  apply mixed_shape_of_queries directData 65 2 28
    mixed_representative_code065 (by decide)
  · rw [mixed_signs_code065]
    decide
  · rw [mixed_numbers_code065]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
