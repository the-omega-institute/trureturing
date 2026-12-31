/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code207Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code207 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code207Facts.holo_dimension_code207
   digest: Exact holo_dimension_code207 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers207 : Array Nat := #[659, 1077, 1215]
def holoSigns207 : Array Int := #[1, 1, 1]

theorem holo_map_data_code207 :
    (directData.holoMaps[207]!.representative,
      directData.holoMaps[207]!.pairNumbers,
      directData.holoMaps[207]!.signs) =
        (4,holoNumbers207,holoSigns207) := by
  exact projection_of_list_query directData.holoMaps 207
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers207,holoSigns207) (by decide +kernel)

theorem holo_representative_code207 : directData.holoMaps[207]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers207 holoSigns207 holo_map_data_code207

theorem holo_numbers_code207 : directData.holoMaps[207]!.pairNumbers = holoNumbers207 :=
  map_numbers_of_tuple _ 4 holoNumbers207 holoSigns207 holo_map_data_code207

theorem holo_signs_code207 : directData.holoMaps[207]!.signs = holoSigns207 :=
  map_signs_of_tuple _ 4 holoNumbers207 holoSigns207 holo_map_data_code207

theorem holo_dimension_code207 :
    ((holoCoordinates directData).gram 207).dimension = 3 :=
  holo_dimension_of_queries directData 207 4 3
    holo_representative_code207 holo_gram_dimension004

theorem holo_shape_code207 :
    directData.holoMaps[207]!.representative < 5 ∧
      directData.holoMaps[207]!.signs.size = directData.holoMaps[207]!.pairNumbers.size ∧
      directData.holoMaps[207]!.pairNumbers.size =
        ((holoCoordinates directData).gram 207).dimension := by
  apply holo_shape_of_queries directData 207 4 3
    holo_representative_code207 (by decide)
  · rw [holo_signs_code207]
    decide
  · rw [holo_numbers_code207]
    decide
  · exact holo_gram_dimension004

def mixedNumbers207 : Array Nat := #[714, 1248, 1446, 2634, 2832, 2958]
def mixedSigns207 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code207 :
    (directData.mixedMaps[207]!.representative,
      directData.mixedMaps[207]!.pairNumbers,
      directData.mixedMaps[207]!.signs) =
        (4,mixedNumbers207,mixedSigns207) := by
  exact projection_of_list_query directData.mixedMaps 207
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers207,mixedSigns207) (by decide +kernel)

theorem mixed_representative_code207 : directData.mixedMaps[207]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers207 mixedSigns207 mixed_map_data_code207

theorem mixed_numbers_code207 : directData.mixedMaps[207]!.pairNumbers = mixedNumbers207 :=
  map_numbers_of_tuple _ 4 mixedNumbers207 mixedSigns207 mixed_map_data_code207

theorem mixed_signs_code207 : directData.mixedMaps[207]!.signs = mixedSigns207 :=
  map_signs_of_tuple _ 4 mixedNumbers207 mixedSigns207 mixed_map_data_code207

theorem mixed_dimension_code207 :
    ((mixedCoordinates directData).gram 207).dimension = 6 :=
  mixed_dimension_of_queries directData 207 4 6
    mixed_representative_code207 mixed_gram_dimension004

theorem mixed_shape_code207 :
    directData.mixedMaps[207]!.representative < 5 ∧
      directData.mixedMaps[207]!.signs.size = directData.mixedMaps[207]!.pairNumbers.size ∧
      directData.mixedMaps[207]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 207).dimension := by
  apply mixed_shape_of_queries directData 207 4 6
    mixed_representative_code207 (by decide)
  · rw [mixed_signs_code207]
    decide
  · rw [mixed_numbers_code207]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
