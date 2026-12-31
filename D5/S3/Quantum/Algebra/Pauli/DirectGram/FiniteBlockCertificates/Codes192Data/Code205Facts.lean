/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code205Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code205 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code205Facts.holo_dimension_code205
   digest: Exact holo_dimension_code205 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers205 : Array Nat := #[173, 539, 652, 598, 709, 424, 874, 2120, 2165]
def holoSigns205 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code205 :
    (directData.holoMaps[205]!.representative,
      directData.holoMaps[205]!.pairNumbers,
      directData.holoMaps[205]!.signs) =
        (3,holoNumbers205,holoSigns205) := by
  exact projection_of_list_query directData.holoMaps 205
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers205,holoSigns205) (by decide +kernel)

theorem holo_representative_code205 : directData.holoMaps[205]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers205 holoSigns205 holo_map_data_code205

theorem holo_numbers_code205 : directData.holoMaps[205]!.pairNumbers = holoNumbers205 :=
  map_numbers_of_tuple _ 3 holoNumbers205 holoSigns205 holo_map_data_code205

theorem holo_signs_code205 : directData.holoMaps[205]!.signs = holoSigns205 :=
  map_signs_of_tuple _ 3 holoNumbers205 holoSigns205 holo_map_data_code205

theorem holo_dimension_code205 :
    ((holoCoordinates directData).gram 205).dimension = 9 :=
  holo_dimension_of_queries directData 205 3 9
    holo_representative_code205 holo_gram_dimension003

theorem holo_shape_code205 :
    directData.holoMaps[205]!.representative < 5 ∧
      directData.holoMaps[205]!.signs.size = directData.holoMaps[205]!.pairNumbers.size ∧
      directData.holoMaps[205]!.pairNumbers.size =
        ((holoCoordinates directData).gram 205).dimension := by
  apply holo_shape_of_queries directData 205 3 9
    holo_representative_code205 (by decide)
  · rw [holo_signs_code205]
    decide
  · rw [holo_numbers_code205]
    decide
  · exact holo_gram_dimension003

def mixedNumbers205 : Array Nat := #[176, 575, 707, 643, 775, 445, 979, 2489, 2621, 2557, 2689, 2816, 2761, 2887, 3345, 3543, 4005, 4203]
def mixedSigns205 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code205 :
    (directData.mixedMaps[205]!.representative,
      directData.mixedMaps[205]!.pairNumbers,
      directData.mixedMaps[205]!.signs) =
        (3,mixedNumbers205,mixedSigns205) := by
  exact projection_of_list_query directData.mixedMaps 205
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers205,mixedSigns205) (by decide +kernel)

theorem mixed_representative_code205 : directData.mixedMaps[205]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers205 mixedSigns205 mixed_map_data_code205

theorem mixed_numbers_code205 : directData.mixedMaps[205]!.pairNumbers = mixedNumbers205 :=
  map_numbers_of_tuple _ 3 mixedNumbers205 mixedSigns205 mixed_map_data_code205

theorem mixed_signs_code205 : directData.mixedMaps[205]!.signs = mixedSigns205 :=
  map_signs_of_tuple _ 3 mixedNumbers205 mixedSigns205 mixed_map_data_code205

theorem mixed_dimension_code205 :
    ((mixedCoordinates directData).gram 205).dimension = 18 :=
  mixed_dimension_of_queries directData 205 3 18
    mixed_representative_code205 mixed_gram_dimension003

theorem mixed_shape_code205 :
    directData.mixedMaps[205]!.representative < 5 ∧
      directData.mixedMaps[205]!.signs.size = directData.mixedMaps[205]!.pairNumbers.size ∧
      directData.mixedMaps[205]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 205).dimension := by
  apply mixed_shape_of_queries directData 205 3 18
    mixed_representative_code205 (by decide)
  · rw [mixed_signs_code205]
    decide
  · rw [mixed_numbers_code205]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
