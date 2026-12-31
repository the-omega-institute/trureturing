/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code037Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code037 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code037Facts.holo_dimension_code037
   digest: Exact holo_dimension_code037 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers037 : Array Nat := #[304, 1586, 1720, 1758, 1788, 1475, 1175, 2157, 2217]
def holoSigns037 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code037 :
    (directData.holoMaps[37]!.representative,
      directData.holoMaps[37]!.pairNumbers,
      directData.holoMaps[37]!.signs) =
        (3,holoNumbers037,holoSigns037) := by
  exact projection_of_list_query directData.holoMaps 37
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers037,holoSigns037) (by decide +kernel)

theorem holo_representative_code037 : directData.holoMaps[37]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers037 holoSigns037 holo_map_data_code037

theorem holo_numbers_code037 : directData.holoMaps[37]!.pairNumbers = holoNumbers037 :=
  map_numbers_of_tuple _ 3 holoNumbers037 holoSigns037 holo_map_data_code037

theorem holo_signs_code037 : directData.holoMaps[37]!.signs = holoSigns037 :=
  map_signs_of_tuple _ 3 holoNumbers037 holoSigns037 holo_map_data_code037

theorem holo_dimension_code037 :
    ((holoCoordinates directData).gram 37).dimension = 9 :=
  holo_dimension_of_queries directData 37 3 9
    holo_representative_code037 holo_gram_dimension003

theorem holo_shape_code037 :
    directData.holoMaps[37]!.representative < 5 ∧
      directData.holoMaps[37]!.signs.size = directData.holoMaps[37]!.pairNumbers.size ∧
      directData.holoMaps[37]!.pairNumbers.size =
        ((holoCoordinates directData).gram 37).dimension := by
  apply holo_shape_of_queries directData 37 3 9
    holo_representative_code037 (by decide)
  · rw [holo_signs_code037]
    decide
  · rw [holo_numbers_code037]
    decide
  · exact holo_gram_dimension003

def mixedNumbers037 : Array Nat := #[314, 2051, 2315, 2388, 2454, 1853, 1385, 2513, 2777, 2850, 2916, 3086, 3035, 2975, 3483, 3813, 4143, 4473]
def mixedSigns037 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code037 :
    (directData.mixedMaps[37]!.representative,
      directData.mixedMaps[37]!.pairNumbers,
      directData.mixedMaps[37]!.signs) =
        (3,mixedNumbers037,mixedSigns037) := by
  exact projection_of_list_query directData.mixedMaps 37
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers037,mixedSigns037) (by decide +kernel)

theorem mixed_representative_code037 : directData.mixedMaps[37]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers037 mixedSigns037 mixed_map_data_code037

theorem mixed_numbers_code037 : directData.mixedMaps[37]!.pairNumbers = mixedNumbers037 :=
  map_numbers_of_tuple _ 3 mixedNumbers037 mixedSigns037 mixed_map_data_code037

theorem mixed_signs_code037 : directData.mixedMaps[37]!.signs = mixedSigns037 :=
  map_signs_of_tuple _ 3 mixedNumbers037 mixedSigns037 mixed_map_data_code037

theorem mixed_dimension_code037 :
    ((mixedCoordinates directData).gram 37).dimension = 18 :=
  mixed_dimension_of_queries directData 37 3 18
    mixed_representative_code037 mixed_gram_dimension003

theorem mixed_shape_code037 :
    directData.mixedMaps[37]!.representative < 5 ∧
      directData.mixedMaps[37]!.signs.size = directData.mixedMaps[37]!.pairNumbers.size ∧
      directData.mixedMaps[37]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 37).dimension := by
  apply mixed_shape_of_queries directData 37 3 18
    mixed_representative_code037 (by decide)
  · rw [mixed_signs_code037]
    decide
  · rw [mixed_numbers_code037]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
