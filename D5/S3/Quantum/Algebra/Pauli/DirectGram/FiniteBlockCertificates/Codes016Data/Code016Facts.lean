/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code016Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code016 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code016Facts.holo_dimension_code016
   digest: Exact holo_dimension_code016 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers016 : Array Nat := #[57, 124, 190, 255, 319, 562, 789, 1000, 1330, 1611, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057]
def holoSigns016 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code016 :
    (directData.holoMaps[16]!.representative,
      directData.holoMaps[16]!.pairNumbers,
      directData.holoMaps[16]!.signs) =
        (1,holoNumbers016,holoSigns016) := by
  exact projection_of_list_query directData.holoMaps 16
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers016,holoSigns016) (by decide +kernel)

theorem holo_representative_code016 : directData.holoMaps[16]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers016 holoSigns016 holo_map_data_code016

theorem holo_numbers_code016 : directData.holoMaps[16]!.pairNumbers = holoNumbers016 :=
  map_numbers_of_tuple _ 1 holoNumbers016 holoSigns016 holo_map_data_code016

theorem holo_signs_code016 : directData.holoMaps[16]!.signs = holoSigns016 :=
  map_signs_of_tuple _ 1 holoNumbers016 holoSigns016 holo_map_data_code016

theorem holo_dimension_code016 :
    ((holoCoordinates directData).gram 16).dimension = 20 :=
  holo_dimension_of_queries directData 16 1 20
    holo_representative_code016 holo_gram_dimension001

theorem holo_shape_code016 :
    directData.holoMaps[16]!.representative < 5 ∧
      directData.holoMaps[16]!.signs.size = directData.holoMaps[16]!.pairNumbers.size ∧
      directData.holoMaps[16]!.pairNumbers.size =
        ((holoCoordinates directData).gram 16).dimension := by
  apply holo_shape_of_queries directData 16 1 20
    holo_representative_code016 (by decide)
  · rw [holo_signs_code016]
    decide
  · rw [holo_numbers_code016]
    decide
  · exact holo_gram_dimension001

def mixedNumbers016 : Array Nat := #[57, 125, 193, 261, 329, 598, 867, 1136, 1606, 2076, 3819, 3887, 3955, 4023, 4091, 4162, 4233, 4304, 4378, 4452, 3186, 3254, 3322, 3390, 3458, 3526, 3594, 3662, 3730, 3798, 2526, 2594, 2662, 2730, 2798, 2866, 2934, 3002, 3070, 3138]
def mixedSigns016 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code016 :
    (directData.mixedMaps[16]!.representative,
      directData.mixedMaps[16]!.pairNumbers,
      directData.mixedMaps[16]!.signs) =
        (1,mixedNumbers016,mixedSigns016) := by
  exact projection_of_list_query directData.mixedMaps 16
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers016,mixedSigns016) (by decide +kernel)

theorem mixed_representative_code016 : directData.mixedMaps[16]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers016 mixedSigns016 mixed_map_data_code016

theorem mixed_numbers_code016 : directData.mixedMaps[16]!.pairNumbers = mixedNumbers016 :=
  map_numbers_of_tuple _ 1 mixedNumbers016 mixedSigns016 mixed_map_data_code016

theorem mixed_signs_code016 : directData.mixedMaps[16]!.signs = mixedSigns016 :=
  map_signs_of_tuple _ 1 mixedNumbers016 mixedSigns016 mixed_map_data_code016

theorem mixed_dimension_code016 :
    ((mixedCoordinates directData).gram 16).dimension = 40 :=
  mixed_dimension_of_queries directData 16 1 40
    mixed_representative_code016 mixed_gram_dimension001

theorem mixed_shape_code016 :
    directData.mixedMaps[16]!.representative < 5 ∧
      directData.mixedMaps[16]!.signs.size = directData.mixedMaps[16]!.pairNumbers.size ∧
      directData.mixedMaps[16]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 16).dimension := by
  apply mixed_shape_of_queries directData 16 1 40
    mixed_representative_code016 (by decide)
  · rw [mixed_signs_code016]
    decide
  · rw [mixed_numbers_code016]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
