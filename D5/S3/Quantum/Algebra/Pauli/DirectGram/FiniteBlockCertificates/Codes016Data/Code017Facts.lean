/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code017Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code017 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code017Facts.holo_dimension_code017
   digest: Exact holo_dimension_code017 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers017 : Array Nat := #[47, 114, 180, 245, 309, 552, 779, 990, 1320, 1601, 1833, 1863, 1892, 1920, 1947, 1973, 1998, 2022, 2045, 2067]
def holoSigns017 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code017 :
    (directData.holoMaps[17]!.representative,
      directData.holoMaps[17]!.pairNumbers,
      directData.holoMaps[17]!.signs) =
        (1,holoNumbers017,holoSigns017) := by
  exact projection_of_list_query directData.holoMaps 17
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers017,holoSigns017) (by decide +kernel)

theorem holo_representative_code017 : directData.holoMaps[17]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers017 holoSigns017 holo_map_data_code017

theorem holo_numbers_code017 : directData.holoMaps[17]!.pairNumbers = holoNumbers017 :=
  map_numbers_of_tuple _ 1 holoNumbers017 holoSigns017 holo_map_data_code017

theorem holo_signs_code017 : directData.holoMaps[17]!.signs = holoSigns017 :=
  map_signs_of_tuple _ 1 holoNumbers017 holoSigns017 holo_map_data_code017

theorem holo_dimension_code017 :
    ((holoCoordinates directData).gram 17).dimension = 20 :=
  holo_dimension_of_queries directData 17 1 20
    holo_representative_code017 holo_gram_dimension001

theorem holo_shape_code017 :
    directData.holoMaps[17]!.representative < 5 ∧
      directData.holoMaps[17]!.signs.size = directData.holoMaps[17]!.pairNumbers.size ∧
      directData.holoMaps[17]!.pairNumbers.size =
        ((holoCoordinates directData).gram 17).dimension := by
  apply holo_shape_of_queries directData 17 1 20
    holo_representative_code017 (by decide)
  · rw [holo_signs_code017]
    decide
  · rw [holo_numbers_code017]
    decide
  · exact holo_gram_dimension001

def mixedNumbers017 : Array Nat := #[47, 115, 183, 251, 319, 588, 857, 1126, 1596, 2066, 3149, 3217, 3285, 3353, 3421, 3492, 3563, 3634, 3708, 3782, 2536, 2604, 2672, 2740, 2808, 2876, 2944, 3012, 3080, 3148, 3856, 3924, 3992, 4060, 4128, 4196, 4264, 4332, 4400, 4468]
def mixedSigns017 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code017 :
    (directData.mixedMaps[17]!.representative,
      directData.mixedMaps[17]!.pairNumbers,
      directData.mixedMaps[17]!.signs) =
        (1,mixedNumbers017,mixedSigns017) := by
  exact projection_of_list_query directData.mixedMaps 17
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers017,mixedSigns017) (by decide +kernel)

theorem mixed_representative_code017 : directData.mixedMaps[17]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers017 mixedSigns017 mixed_map_data_code017

theorem mixed_numbers_code017 : directData.mixedMaps[17]!.pairNumbers = mixedNumbers017 :=
  map_numbers_of_tuple _ 1 mixedNumbers017 mixedSigns017 mixed_map_data_code017

theorem mixed_signs_code017 : directData.mixedMaps[17]!.signs = mixedSigns017 :=
  map_signs_of_tuple _ 1 mixedNumbers017 mixedSigns017 mixed_map_data_code017

theorem mixed_dimension_code017 :
    ((mixedCoordinates directData).gram 17).dimension = 40 :=
  mixed_dimension_of_queries directData 17 1 40
    mixed_representative_code017 mixed_gram_dimension001

theorem mixed_shape_code017 :
    directData.mixedMaps[17]!.representative < 5 ∧
      directData.mixedMaps[17]!.signs.size = directData.mixedMaps[17]!.pairNumbers.size ∧
      directData.mixedMaps[17]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 17).dimension := by
  apply mixed_shape_of_queries directData 17 1 40
    mixed_representative_code017 (by decide)
  · rw [mixed_signs_code017]
    decide
  · rw [mixed_numbers_code017]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
