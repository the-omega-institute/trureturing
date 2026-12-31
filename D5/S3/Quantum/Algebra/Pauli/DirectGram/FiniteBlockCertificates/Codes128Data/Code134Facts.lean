/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code134Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code134 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code134Facts.holo_dimension_code134
   digest: Exact holo_dimension_code134 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers134 : Array Nat := #[215, 277, 457, 398, 338, 693, 906, 1425, 1464]
def holoSigns134 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code134 :
    (directData.holoMaps[134]!.representative,
      directData.holoMaps[134]!.pairNumbers,
      directData.holoMaps[134]!.signs) =
        (3,holoNumbers134,holoSigns134) := by
  exact projection_of_list_query directData.holoMaps 134
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers134,holoSigns134) (by decide +kernel)

theorem holo_representative_code134 : directData.holoMaps[134]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers134 holoSigns134 holo_map_data_code134

theorem holo_numbers_code134 : directData.holoMaps[134]!.pairNumbers = holoNumbers134 :=
  map_numbers_of_tuple _ 3 holoNumbers134 holoSigns134 holo_map_data_code134

theorem holo_signs_code134 : directData.holoMaps[134]!.signs = holoSigns134 :=
  map_signs_of_tuple _ 3 holoNumbers134 holoSigns134 holo_map_data_code134

theorem holo_dimension_code134 :
    ((holoCoordinates directData).gram 134).dimension = 9 :=
  holo_dimension_of_queries directData 134 3 9
    holo_representative_code134 holo_gram_dimension003

theorem holo_shape_code134 :
    directData.holoMaps[134]!.representative < 5 ∧
      directData.holoMaps[134]!.signs.size = directData.holoMaps[134]!.pairNumbers.size ∧
      directData.holoMaps[134]!.pairNumbers.size =
        ((holoCoordinates directData).gram 134).dimension := by
  apply holo_shape_of_queries directData 134 3 9
    holo_representative_code134 (by decide)
  · rw [holo_signs_code134]
    decide
  · rw [holo_numbers_code134]
    decide
  · exact holo_gram_dimension003

def mixedNumbers134 : Array Nat := #[221, 287, 485, 419, 353, 759, 1026, 1079, 1277, 1211, 1145, 1343, 1422, 1485, 1776, 1842, 2238, 2304]
def mixedSigns134 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code134 :
    (directData.mixedMaps[134]!.representative,
      directData.mixedMaps[134]!.pairNumbers,
      directData.mixedMaps[134]!.signs) =
        (3,mixedNumbers134,mixedSigns134) := by
  exact projection_of_list_query directData.mixedMaps 134
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers134,mixedSigns134) (by decide +kernel)

theorem mixed_representative_code134 : directData.mixedMaps[134]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers134 mixedSigns134 mixed_map_data_code134

theorem mixed_numbers_code134 : directData.mixedMaps[134]!.pairNumbers = mixedNumbers134 :=
  map_numbers_of_tuple _ 3 mixedNumbers134 mixedSigns134 mixed_map_data_code134

theorem mixed_signs_code134 : directData.mixedMaps[134]!.signs = mixedSigns134 :=
  map_signs_of_tuple _ 3 mixedNumbers134 mixedSigns134 mixed_map_data_code134

theorem mixed_dimension_code134 :
    ((mixedCoordinates directData).gram 134).dimension = 18 :=
  mixed_dimension_of_queries directData 134 3 18
    mixed_representative_code134 mixed_gram_dimension003

theorem mixed_shape_code134 :
    directData.mixedMaps[134]!.representative < 5 ∧
      directData.mixedMaps[134]!.signs.size = directData.mixedMaps[134]!.pairNumbers.size ∧
      directData.mixedMaps[134]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 134).dimension := by
  apply mixed_shape_of_queries directData 134 3 18
    mixed_representative_code134 (by decide)
  · rw [mixed_signs_code134]
    decide
  · rw [mixed_numbers_code134]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
