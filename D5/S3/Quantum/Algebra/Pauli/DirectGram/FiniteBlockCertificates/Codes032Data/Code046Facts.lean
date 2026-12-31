/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code046Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code046 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code046Facts.holo_dimension_code046
   digest: Exact holo_dimension_code046 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers046 : Array Nat := #[93, 282, 343, 407, 466, 587, 808, 1020, 1161]
def holoSigns046 : Array Int := #[1, 1, 1, 1, 1, 1, 1, (-1), (-1)]

theorem holo_map_data_code046 :
    (directData.holoMaps[46]!.representative,
      directData.holoMaps[46]!.pairNumbers,
      directData.holoMaps[46]!.signs) =
        (3,holoNumbers046,holoSigns046) := by
  exact projection_of_list_query directData.holoMaps 46
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers046,holoSigns046) (by decide +kernel)

theorem holo_representative_code046 : directData.holoMaps[46]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers046 holoSigns046 holo_map_data_code046

theorem holo_numbers_code046 : directData.holoMaps[46]!.pairNumbers = holoNumbers046 :=
  map_numbers_of_tuple _ 3 holoNumbers046 holoSigns046 holo_map_data_code046

theorem holo_signs_code046 : directData.holoMaps[46]!.signs = holoSigns046 :=
  map_signs_of_tuple _ 3 holoNumbers046 holoSigns046 holo_map_data_code046

theorem holo_dimension_code046 :
    ((holoCoordinates directData).gram 46).dimension = 9 :=
  holo_dimension_of_queries directData 46 3 9
    holo_representative_code046 holo_gram_dimension003

theorem holo_shape_code046 :
    directData.holoMaps[46]!.representative < 5 ∧
      directData.holoMaps[46]!.signs.size = directData.holoMaps[46]!.pairNumbers.size ∧
      directData.holoMaps[46]!.pairNumbers.size =
        ((holoCoordinates directData).gram 46).dimension := by
  apply holo_shape_of_queries directData 46 3 9
    holo_representative_code046 (by decide)
  · rw [holo_signs_code046]
    decide
  · rw [holo_numbers_code046]
    decide
  · exact holo_gram_dimension003

def mixedNumbers046 : Array Nat := #[94, 292, 358, 428, 494, 632, 899, 1546, 1612, 1682, 1748, 1810, 1889, 1952, 1173, 1371, 2097, 2295]
def mixedSigns046 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code046 :
    (directData.mixedMaps[46]!.representative,
      directData.mixedMaps[46]!.pairNumbers,
      directData.mixedMaps[46]!.signs) =
        (3,mixedNumbers046,mixedSigns046) := by
  exact projection_of_list_query directData.mixedMaps 46
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers046,mixedSigns046) (by decide +kernel)

theorem mixed_representative_code046 : directData.mixedMaps[46]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers046 mixedSigns046 mixed_map_data_code046

theorem mixed_numbers_code046 : directData.mixedMaps[46]!.pairNumbers = mixedNumbers046 :=
  map_numbers_of_tuple _ 3 mixedNumbers046 mixedSigns046 mixed_map_data_code046

theorem mixed_signs_code046 : directData.mixedMaps[46]!.signs = mixedSigns046 :=
  map_signs_of_tuple _ 3 mixedNumbers046 mixedSigns046 mixed_map_data_code046

theorem mixed_dimension_code046 :
    ((mixedCoordinates directData).gram 46).dimension = 18 :=
  mixed_dimension_of_queries directData 46 3 18
    mixed_representative_code046 mixed_gram_dimension003

theorem mixed_shape_code046 :
    directData.mixedMaps[46]!.representative < 5 ∧
      directData.mixedMaps[46]!.signs.size = directData.mixedMaps[46]!.pairNumbers.size ∧
      directData.mixedMaps[46]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 46).dimension := by
  apply mixed_shape_of_queries directData 46 3 18
    mixed_representative_code046 (by decide)
  · rw [mixed_signs_code046]
    decide
  · rw [mixed_numbers_code046]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
