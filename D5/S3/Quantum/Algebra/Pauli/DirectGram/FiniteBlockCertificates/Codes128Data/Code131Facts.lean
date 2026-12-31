/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code131Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code131 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes128Data/Code131Facts.holo_dimension_code131
   digest: Exact holo_dimension_code131 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers131 : Array Nat := #[239, 976, 1120, 1073, 1025, 1437, 1695, 2139, 2193]
def holoSigns131 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem holo_map_data_code131 :
    (directData.holoMaps[131]!.representative,
      directData.holoMaps[131]!.pairNumbers,
      directData.holoMaps[131]!.signs) =
        (3,holoNumbers131,holoSigns131) := by
  exact projection_of_list_query directData.holoMaps 131
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers131,holoSigns131) (by decide +kernel)

theorem holo_representative_code131 : directData.holoMaps[131]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers131 holoSigns131 holo_map_data_code131

theorem holo_numbers_code131 : directData.holoMaps[131]!.pairNumbers = holoNumbers131 :=
  map_numbers_of_tuple _ 3 holoNumbers131 holoSigns131 holo_map_data_code131

theorem holo_signs_code131 : directData.holoMaps[131]!.signs = holoSigns131 :=
  map_signs_of_tuple _ 3 holoNumbers131 holoSigns131 holo_map_data_code131

theorem holo_dimension_code131 :
    ((holoCoordinates directData).gram 131).dimension = 9 :=
  holo_dimension_of_queries directData 131 3 9
    holo_representative_code131 holo_gram_dimension003

theorem holo_shape_code131 :
    directData.holoMaps[131]!.representative < 5 ∧
      directData.holoMaps[131]!.signs.size = directData.holoMaps[131]!.pairNumbers.size ∧
      directData.holoMaps[131]!.pairNumbers.size =
        ((holoCoordinates directData).gram 131).dimension := by
  apply holo_shape_of_queries directData 131 3 9
    holo_representative_code131 (by decide)
  · rw [holo_signs_code131]
    decide
  · rw [holo_numbers_code131]
    decide
  · exact holo_gram_dimension003

def mixedNumbers131 : Array Nat := #[245, 1112, 1310, 1244, 1178, 1788, 2256, 2498, 2696, 2630, 2564, 2951, 3048, 3108, 3414, 3678, 4074, 4338]
def mixedSigns131 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code131 :
    (directData.mixedMaps[131]!.representative,
      directData.mixedMaps[131]!.pairNumbers,
      directData.mixedMaps[131]!.signs) =
        (3,mixedNumbers131,mixedSigns131) := by
  exact projection_of_list_query directData.mixedMaps 131
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers131,mixedSigns131) (by decide +kernel)

theorem mixed_representative_code131 : directData.mixedMaps[131]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers131 mixedSigns131 mixed_map_data_code131

theorem mixed_numbers_code131 : directData.mixedMaps[131]!.pairNumbers = mixedNumbers131 :=
  map_numbers_of_tuple _ 3 mixedNumbers131 mixedSigns131 mixed_map_data_code131

theorem mixed_signs_code131 : directData.mixedMaps[131]!.signs = mixedSigns131 :=
  map_signs_of_tuple _ 3 mixedNumbers131 mixedSigns131 mixed_map_data_code131

theorem mixed_dimension_code131 :
    ((mixedCoordinates directData).gram 131).dimension = 18 :=
  mixed_dimension_of_queries directData 131 3 18
    mixed_representative_code131 mixed_gram_dimension003

theorem mixed_shape_code131 :
    directData.mixedMaps[131]!.representative < 5 ∧
      directData.mixedMaps[131]!.signs.size = directData.mixedMaps[131]!.pairNumbers.size ∧
      directData.mixedMaps[131]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 131).dimension := by
  apply mixed_shape_of_queries directData 131 3 18
    mixed_representative_code131 (by decide)
  · rw [mixed_signs_code131]
    decide
  · rw [mixed_numbers_code131]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes128Data
