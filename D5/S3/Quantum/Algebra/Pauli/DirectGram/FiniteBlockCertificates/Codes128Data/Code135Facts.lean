/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code135Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code135 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code135Facts.holo_dimension_code135
   digest: Exact holo_dimension_code135 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers135 : Array Nat := #[485, 1124, 1170]
def holoSigns135 : Array Int := #[1, 1, 1]

theorem holo_map_data_code135 :
    (directData.holoMaps[135]!.representative,
      directData.holoMaps[135]!.pairNumbers,
      directData.holoMaps[135]!.signs) =
        (4,holoNumbers135,holoSigns135) := by
  exact projection_of_list_query directData.holoMaps 135
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers135,holoSigns135) (by decide +kernel)

theorem holo_representative_code135 : directData.holoMaps[135]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers135 holoSigns135 holo_map_data_code135

theorem holo_numbers_code135 : directData.holoMaps[135]!.pairNumbers = holoNumbers135 :=
  map_numbers_of_tuple _ 4 holoNumbers135 holoSigns135 holo_map_data_code135

theorem holo_signs_code135 : directData.holoMaps[135]!.signs = holoSigns135 :=
  map_signs_of_tuple _ 4 holoNumbers135 holoSigns135 holo_map_data_code135

theorem holo_dimension_code135 :
    ((holoCoordinates directData).gram 135).dimension = 3 :=
  holo_dimension_of_queries directData 135 4 3
    holo_representative_code135 holo_gram_dimension004

theorem holo_shape_code135 :
    directData.holoMaps[135]!.representative < 5 ∧
      directData.holoMaps[135]!.signs.size = directData.holoMaps[135]!.pairNumbers.size ∧
      directData.holoMaps[135]!.pairNumbers.size =
        ((holoCoordinates directData).gram 135).dimension := by
  apply holo_shape_of_queries directData 135 4 3
    holo_representative_code135 (by decide)
  · rw [holo_signs_code135]
    decide
  · rw [holo_numbers_code135]
    decide
  · exact holo_gram_dimension004

def mixedNumbers135 : Array Nat := #[513, 1314, 1380, 2700, 2766, 2955]
def mixedSigns135 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code135 :
    (directData.mixedMaps[135]!.representative,
      directData.mixedMaps[135]!.pairNumbers,
      directData.mixedMaps[135]!.signs) =
        (4,mixedNumbers135,mixedSigns135) := by
  exact projection_of_list_query directData.mixedMaps 135
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers135,mixedSigns135) (by decide +kernel)

theorem mixed_representative_code135 : directData.mixedMaps[135]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers135 mixedSigns135 mixed_map_data_code135

theorem mixed_numbers_code135 : directData.mixedMaps[135]!.pairNumbers = mixedNumbers135 :=
  map_numbers_of_tuple _ 4 mixedNumbers135 mixedSigns135 mixed_map_data_code135

theorem mixed_signs_code135 : directData.mixedMaps[135]!.signs = mixedSigns135 :=
  map_signs_of_tuple _ 4 mixedNumbers135 mixedSigns135 mixed_map_data_code135

theorem mixed_dimension_code135 :
    ((mixedCoordinates directData).gram 135).dimension = 6 :=
  mixed_dimension_of_queries directData 135 4 6
    mixed_representative_code135 mixed_gram_dimension004

theorem mixed_shape_code135 :
    directData.mixedMaps[135]!.representative < 5 ∧
      directData.mixedMaps[135]!.signs.size = directData.mixedMaps[135]!.pairNumbers.size ∧
      directData.mixedMaps[135]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 135).dimension := by
  apply mixed_shape_of_queries directData 135 4 6
    mixed_representative_code135 (by decide)
  · rw [mixed_signs_code135]
    decide
  · rw [mixed_numbers_code135]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
