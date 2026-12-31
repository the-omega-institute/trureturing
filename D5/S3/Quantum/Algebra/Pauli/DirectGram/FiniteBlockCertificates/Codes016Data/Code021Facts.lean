/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code021Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code021 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code021Facts.holo_dimension_code021
   digest: Exact holo_dimension_code021 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers021 : Array Nat := #[51, 305, 368, 430, 491, 1184, 1486, 1739, 553, 778, 1837, 1943, 1974, 1997]
def holoSigns021 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code021 :
    (directData.holoMaps[21]!.representative,
      directData.holoMaps[21]!.pairNumbers,
      directData.holoMaps[21]!.signs) =
        (2,holoNumbers021,holoSigns021) := by
  exact projection_of_list_query directData.holoMaps 21
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers021,holoSigns021) (by decide +kernel)

theorem holo_representative_code021 : directData.holoMaps[21]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers021 holoSigns021 holo_map_data_code021

theorem holo_numbers_code021 : directData.holoMaps[21]!.pairNumbers = holoNumbers021 :=
  map_numbers_of_tuple _ 2 holoNumbers021 holoSigns021 holo_map_data_code021

theorem holo_signs_code021 : directData.holoMaps[21]!.signs = holoSigns021 :=
  map_signs_of_tuple _ 2 holoNumbers021 holoSigns021 holo_map_data_code021

theorem holo_dimension_code021 :
    ((holoCoordinates directData).gram 21).dimension = 14 :=
  holo_dimension_of_queries directData 21 2 14
    holo_representative_code021 holo_gram_dimension002

theorem holo_shape_code021 :
    directData.holoMaps[21]!.representative < 5 ∧
      directData.holoMaps[21]!.signs.size = directData.holoMaps[21]!.pairNumbers.size ∧
      directData.holoMaps[21]!.pairNumbers.size =
        ((holoCoordinates directData).gram 21).dimension := by
  apply holo_shape_of_queries directData 21 2 14
    holo_representative_code021 (by decide)
  · rw [holo_signs_code021]
    decide
  · rw [holo_numbers_code021]
    decide
  · exact holo_gram_dimension002

def mixedNumbers021 : Array Nat := #[51, 315, 383, 451, 519, 1394, 1864, 2334, 589, 856, 3153, 3221, 3289, 3357, 3638, 3712, 3786, 3417, 3496, 3559, 2540, 2804, 2877, 2943, 3860, 4124, 4197, 4263]
def mixedSigns021 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code021 :
    (directData.mixedMaps[21]!.representative,
      directData.mixedMaps[21]!.pairNumbers,
      directData.mixedMaps[21]!.signs) =
        (2,mixedNumbers021,mixedSigns021) := by
  exact projection_of_list_query directData.mixedMaps 21
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers021,mixedSigns021) (by decide +kernel)

theorem mixed_representative_code021 : directData.mixedMaps[21]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers021 mixedSigns021 mixed_map_data_code021

theorem mixed_numbers_code021 : directData.mixedMaps[21]!.pairNumbers = mixedNumbers021 :=
  map_numbers_of_tuple _ 2 mixedNumbers021 mixedSigns021 mixed_map_data_code021

theorem mixed_signs_code021 : directData.mixedMaps[21]!.signs = mixedSigns021 :=
  map_signs_of_tuple _ 2 mixedNumbers021 mixedSigns021 mixed_map_data_code021

theorem mixed_dimension_code021 :
    ((mixedCoordinates directData).gram 21).dimension = 28 :=
  mixed_dimension_of_queries directData 21 2 28
    mixed_representative_code021 mixed_gram_dimension002

theorem mixed_shape_code021 :
    directData.mixedMaps[21]!.representative < 5 ∧
      directData.mixedMaps[21]!.signs.size = directData.mixedMaps[21]!.pairNumbers.size ∧
      directData.mixedMaps[21]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 21).dimension := by
  apply mixed_shape_of_queries directData 21 2 28
    mixed_representative_code021 (by decide)
  · rw [mixed_signs_code021]
    decide
  · rw [mixed_numbers_code021]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
