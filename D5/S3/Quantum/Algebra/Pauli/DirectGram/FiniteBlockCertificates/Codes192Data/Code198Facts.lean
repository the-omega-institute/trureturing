/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code198Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code198 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code198Facts.holo_dimension_code198
   digest: Exact holo_dimension_code198 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers198 : Array Nat := #[216, 519, 687, 632, 576, 463, 905, 1426, 1503]
def holoSigns198 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code198 :
    (directData.holoMaps[198]!.representative,
      directData.holoMaps[198]!.pairNumbers,
      directData.holoMaps[198]!.signs) =
        (3,holoNumbers198,holoSigns198) := by
  exact projection_of_list_query directData.holoMaps 198
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers198,holoSigns198) (by decide +kernel)

theorem holo_representative_code198 : directData.holoMaps[198]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers198 holoSigns198 holo_map_data_code198

theorem holo_numbers_code198 : directData.holoMaps[198]!.pairNumbers = holoNumbers198 :=
  map_numbers_of_tuple _ 3 holoNumbers198 holoSigns198 holo_map_data_code198

theorem holo_signs_code198 : directData.holoMaps[198]!.signs = holoSigns198 :=
  map_signs_of_tuple _ 3 holoNumbers198 holoSigns198 holo_map_data_code198

theorem holo_dimension_code198 :
    ((holoCoordinates directData).gram 198).dimension = 9 :=
  holo_dimension_of_queries directData 198 3 9
    holo_representative_code198 holo_gram_dimension003

theorem holo_shape_code198 :
    directData.holoMaps[198]!.representative < 5 ∧
      directData.holoMaps[198]!.signs.size = directData.holoMaps[198]!.pairNumbers.size ∧
      directData.holoMaps[198]!.pairNumbers.size =
        ((holoCoordinates directData).gram 198).dimension := by
  apply holo_shape_of_queries directData 198 3 9
    holo_representative_code198 (by decide)
  · rw [holo_signs_code198]
    decide
  · rw [holo_numbers_code198]
    decide
  · exact holo_gram_dimension003

def mixedNumbers198 : Array Nat := #[222, 555, 753, 687, 621, 491, 1025, 1083, 1281, 1215, 1149, 1410, 1355, 1481, 1777, 1909, 2239, 2371]
def mixedSigns198 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code198 :
    (directData.mixedMaps[198]!.representative,
      directData.mixedMaps[198]!.pairNumbers,
      directData.mixedMaps[198]!.signs) =
        (3,mixedNumbers198,mixedSigns198) := by
  exact projection_of_list_query directData.mixedMaps 198
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers198,mixedSigns198) (by decide +kernel)

theorem mixed_representative_code198 : directData.mixedMaps[198]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers198 mixedSigns198 mixed_map_data_code198

theorem mixed_numbers_code198 : directData.mixedMaps[198]!.pairNumbers = mixedNumbers198 :=
  map_numbers_of_tuple _ 3 mixedNumbers198 mixedSigns198 mixed_map_data_code198

theorem mixed_signs_code198 : directData.mixedMaps[198]!.signs = mixedSigns198 :=
  map_signs_of_tuple _ 3 mixedNumbers198 mixedSigns198 mixed_map_data_code198

theorem mixed_dimension_code198 :
    ((mixedCoordinates directData).gram 198).dimension = 18 :=
  mixed_dimension_of_queries directData 198 3 18
    mixed_representative_code198 mixed_gram_dimension003

theorem mixed_shape_code198 :
    directData.mixedMaps[198]!.representative < 5 ∧
      directData.mixedMaps[198]!.signs.size = directData.mixedMaps[198]!.pairNumbers.size ∧
      directData.mixedMaps[198]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 198).dimension := by
  apply mixed_shape_of_queries directData 198 3 18
    mixed_representative_code198 (by decide)
  · rw [mixed_signs_code198]
    decide
  · rw [mixed_numbers_code198]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
