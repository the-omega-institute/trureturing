/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code157Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code157 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code157Facts.holo_dimension_code157
   digest: Exact holo_dimension_code157 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers157 : Array Nat := #[182, 307, 428, 370, 489, 668, 885, 1894, 1945]
def holoSigns157 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code157 :
    (directData.holoMaps[157]!.representative,
      directData.holoMaps[157]!.pairNumbers,
      directData.holoMaps[157]!.signs) =
        (3,holoNumbers157,holoSigns157) := by
  exact projection_of_list_query directData.holoMaps 157
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers157,holoSigns157) (by decide +kernel)

theorem holo_representative_code157 : directData.holoMaps[157]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers157 holoSigns157 holo_map_data_code157

theorem holo_numbers_code157 : directData.holoMaps[157]!.pairNumbers = holoNumbers157 :=
  map_numbers_of_tuple _ 3 holoNumbers157 holoSigns157 holo_map_data_code157

theorem holo_signs_code157 : directData.holoMaps[157]!.signs = holoSigns157 :=
  map_signs_of_tuple _ 3 holoNumbers157 holoSigns157 holo_map_data_code157

theorem holo_dimension_code157 :
    ((holoCoordinates directData).gram 157).dimension = 9 :=
  holo_dimension_of_queries directData 157 3 9
    holo_representative_code157 holo_gram_dimension003

theorem holo_shape_code157 :
    directData.holoMaps[157]!.representative < 5 ∧
      directData.holoMaps[157]!.signs.size = directData.holoMaps[157]!.pairNumbers.size ∧
      directData.holoMaps[157]!.pairNumbers.size =
        ((holoCoordinates directData).gram 157).dimension := by
  apply holo_shape_of_queries directData 157 3 9
    holo_representative_code157 (by decide)
  · rw [holo_signs_code157]
    decide
  · rw [holo_numbers_code157]
    decide
  · exact holo_gram_dimension003

def mixedNumbers157 : Array Nat := #[185, 317, 449, 385, 517, 723, 990, 3155, 3287, 3223, 3355, 3419, 3498, 3561, 2674, 2806, 3994, 4126]
def mixedSigns157 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code157 :
    (directData.mixedMaps[157]!.representative,
      directData.mixedMaps[157]!.pairNumbers,
      directData.mixedMaps[157]!.signs) =
        (3,mixedNumbers157,mixedSigns157) := by
  exact projection_of_list_query directData.mixedMaps 157
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers157,mixedSigns157) (by decide +kernel)

theorem mixed_representative_code157 : directData.mixedMaps[157]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers157 mixedSigns157 mixed_map_data_code157

theorem mixed_numbers_code157 : directData.mixedMaps[157]!.pairNumbers = mixedNumbers157 :=
  map_numbers_of_tuple _ 3 mixedNumbers157 mixedSigns157 mixed_map_data_code157

theorem mixed_signs_code157 : directData.mixedMaps[157]!.signs = mixedSigns157 :=
  map_signs_of_tuple _ 3 mixedNumbers157 mixedSigns157 mixed_map_data_code157

theorem mixed_dimension_code157 :
    ((mixedCoordinates directData).gram 157).dimension = 18 :=
  mixed_dimension_of_queries directData 157 3 18
    mixed_representative_code157 mixed_gram_dimension003

theorem mixed_shape_code157 :
    directData.mixedMaps[157]!.representative < 5 ∧
      directData.mixedMaps[157]!.signs.size = directData.mixedMaps[157]!.pairNumbers.size ∧
      directData.mixedMaps[157]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 157).dimension := by
  apply mixed_shape_of_queries directData 157 3 18
    mixed_representative_code157 (by decide)
  · rw [mixed_signs_code157]
    decide
  · rw [mixed_numbers_code157]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
