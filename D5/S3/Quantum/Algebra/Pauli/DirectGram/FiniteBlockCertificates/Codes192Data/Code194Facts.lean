/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code194Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code194 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code194Facts.holo_dimension_code194
   digest: Exact holo_dimension_code194 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers194 : Array Nat := #[217, 745, 901, 850, 798, 691, 462, 1427, 1541]
def holoSigns194 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code194 :
    (directData.holoMaps[194]!.representative,
      directData.holoMaps[194]!.pairNumbers,
      directData.holoMaps[194]!.signs) =
        (3,holoNumbers194,holoSigns194) := by
  exact projection_of_list_query directData.holoMaps 194
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers194,holoSigns194) (by decide +kernel)

theorem holo_representative_code194 : directData.holoMaps[194]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers194 holoSigns194 holo_map_data_code194

theorem holo_numbers_code194 : directData.holoMaps[194]!.pairNumbers = holoNumbers194 :=
  map_numbers_of_tuple _ 3 holoNumbers194 holoSigns194 holo_map_data_code194

theorem holo_signs_code194 : directData.holoMaps[194]!.signs = holoSigns194 :=
  map_signs_of_tuple _ 3 holoNumbers194 holoSigns194 holo_map_data_code194

theorem holo_dimension_code194 :
    ((holoCoordinates directData).gram 194).dimension = 9 :=
  holo_dimension_of_queries directData 194 3 9
    holo_representative_code194 holo_gram_dimension003

theorem holo_shape_code194 :
    directData.holoMaps[194]!.representative < 5 ∧
      directData.holoMaps[194]!.signs.size = directData.holoMaps[194]!.pairNumbers.size ∧
      directData.holoMaps[194]!.pairNumbers.size =
        ((holoCoordinates directData).gram 194).dimension := by
  apply holo_shape_of_queries directData 194 3 9
    holo_representative_code194 (by decide)
  · rw [holo_signs_code194]
    decide
  · rw [holo_numbers_code194]
    decide
  · exact holo_gram_dimension003

def mixedNumbers194 : Array Nat := #[223, 823, 1021, 955, 889, 757, 490, 1087, 1285, 1219, 1153, 1477, 1414, 1351, 1778, 1976, 2240, 2438]
def mixedSigns194 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code194 :
    (directData.mixedMaps[194]!.representative,
      directData.mixedMaps[194]!.pairNumbers,
      directData.mixedMaps[194]!.signs) =
        (3,mixedNumbers194,mixedSigns194) := by
  exact projection_of_list_query directData.mixedMaps 194
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers194,mixedSigns194) (by decide +kernel)

theorem mixed_representative_code194 : directData.mixedMaps[194]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers194 mixedSigns194 mixed_map_data_code194

theorem mixed_numbers_code194 : directData.mixedMaps[194]!.pairNumbers = mixedNumbers194 :=
  map_numbers_of_tuple _ 3 mixedNumbers194 mixedSigns194 mixed_map_data_code194

theorem mixed_signs_code194 : directData.mixedMaps[194]!.signs = mixedSigns194 :=
  map_signs_of_tuple _ 3 mixedNumbers194 mixedSigns194 mixed_map_data_code194

theorem mixed_dimension_code194 :
    ((mixedCoordinates directData).gram 194).dimension = 18 :=
  mixed_dimension_of_queries directData 194 3 18
    mixed_representative_code194 mixed_gram_dimension003

theorem mixed_shape_code194 :
    directData.mixedMaps[194]!.representative < 5 ∧
      directData.mixedMaps[194]!.signs.size = directData.mixedMaps[194]!.pairNumbers.size ∧
      directData.mixedMaps[194]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 194).dimension := by
  apply mixed_shape_of_queries directData 194 3 18
    mixed_representative_code194 (by decide)
  · rw [mixed_signs_code194]
    decide
  · rw [mixed_numbers_code194]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
