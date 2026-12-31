/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code193Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code193 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code193Facts.holo_dimension_code193
   digest: Exact holo_dimension_code193 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers193 : Array Nat := #[238, 766, 922, 871, 819, 712, 483, 2138, 2180]
def holoSigns193 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code193 :
    (directData.holoMaps[193]!.representative,
      directData.holoMaps[193]!.pairNumbers,
      directData.holoMaps[193]!.signs) =
        (3,holoNumbers193,holoSigns193) := by
  exact projection_of_list_query directData.holoMaps 193
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers193,holoSigns193) (by decide +kernel)

theorem holo_representative_code193 : directData.holoMaps[193]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers193 holoSigns193 holo_map_data_code193

theorem holo_numbers_code193 : directData.holoMaps[193]!.pairNumbers = holoNumbers193 :=
  map_numbers_of_tuple _ 3 holoNumbers193 holoSigns193 holo_map_data_code193

theorem holo_signs_code193 : directData.holoMaps[193]!.signs = holoSigns193 :=
  map_signs_of_tuple _ 3 holoNumbers193 holoSigns193 holo_map_data_code193

theorem holo_dimension_code193 :
    ((holoCoordinates directData).gram 193).dimension = 9 :=
  holo_dimension_of_queries directData 193 3 9
    holo_representative_code193 holo_gram_dimension003

theorem holo_shape_code193 :
    directData.holoMaps[193]!.representative < 5 ∧
      directData.holoMaps[193]!.signs.size = directData.holoMaps[193]!.pairNumbers.size ∧
      directData.holoMaps[193]!.pairNumbers.size =
        ((holoCoordinates directData).gram 193).dimension := by
  apply holo_shape_of_queries directData 193 3 9
    holo_representative_code193 (by decide)
  · rw [holo_signs_code193]
    decide
  · rw [holo_numbers_code193]
    decide
  · exact holo_gram_dimension003

def mixedNumbers193 : Array Nat := #[244, 844, 1042, 976, 910, 778, 511, 2494, 2692, 2626, 2560, 2884, 2821, 2758, 3413, 3611, 4073, 4271]
def mixedSigns193 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code193 :
    (directData.mixedMaps[193]!.representative,
      directData.mixedMaps[193]!.pairNumbers,
      directData.mixedMaps[193]!.signs) =
        (3,mixedNumbers193,mixedSigns193) := by
  exact projection_of_list_query directData.mixedMaps 193
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers193,mixedSigns193) (by decide +kernel)

theorem mixed_representative_code193 : directData.mixedMaps[193]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers193 mixedSigns193 mixed_map_data_code193

theorem mixed_numbers_code193 : directData.mixedMaps[193]!.pairNumbers = mixedNumbers193 :=
  map_numbers_of_tuple _ 3 mixedNumbers193 mixedSigns193 mixed_map_data_code193

theorem mixed_signs_code193 : directData.mixedMaps[193]!.signs = mixedSigns193 :=
  map_signs_of_tuple _ 3 mixedNumbers193 mixedSigns193 mixed_map_data_code193

theorem mixed_dimension_code193 :
    ((mixedCoordinates directData).gram 193).dimension = 18 :=
  mixed_dimension_of_queries directData 193 3 18
    mixed_representative_code193 mixed_gram_dimension003

theorem mixed_shape_code193 :
    directData.mixedMaps[193]!.representative < 5 ∧
      directData.mixedMaps[193]!.signs.size = directData.mixedMaps[193]!.pairNumbers.size ∧
      directData.mixedMaps[193]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 193).dimension := by
  apply mixed_shape_of_queries directData 193 3 18
    mixed_representative_code193 (by decide)
  · rw [mixed_signs_code193]
    decide
  · rw [mixed_numbers_code193]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
