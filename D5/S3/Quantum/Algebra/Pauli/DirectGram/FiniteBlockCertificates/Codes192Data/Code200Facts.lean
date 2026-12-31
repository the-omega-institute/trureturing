/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code200Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code200 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code200Facts.holo_dimension_code200
   digest: Exact holo_dimension_code200 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers200 : Array Nat := #[14, 143, 1057, 1379, 1652, 1876, 2111, 2246, 81, 208, 389, 268, 450, 331]
def holoSigns200 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code200 :
    (directData.holoMaps[200]!.representative,
      directData.holoMaps[200]!.pairNumbers,
      directData.holoMaps[200]!.signs) =
        (2,holoNumbers200,holoSigns200) := by
  exact projection_of_list_query directData.holoMaps 200
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers200,holoSigns200) (by decide +kernel)

theorem holo_representative_code200 : directData.holoMaps[200]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers200 holoSigns200 holo_map_data_code200

theorem holo_numbers_code200 : directData.holoMaps[200]!.pairNumbers = holoNumbers200 :=
  map_numbers_of_tuple _ 2 holoNumbers200 holoSigns200 holo_map_data_code200

theorem holo_signs_code200 : directData.holoMaps[200]!.signs = holoSigns200 :=
  map_signs_of_tuple _ 2 holoNumbers200 holoSigns200 holo_map_data_code200

theorem holo_dimension_code200 :
    ((holoCoordinates directData).gram 200).dimension = 14 :=
  holo_dimension_of_queries directData 200 2 14
    holo_representative_code200 holo_gram_dimension002

theorem holo_shape_code200 :
    directData.holoMaps[200]!.representative < 5 ∧
      directData.holoMaps[200]!.signs.size = directData.holoMaps[200]!.pairNumbers.size ∧
      directData.holoMaps[200]!.pairNumbers.size =
        ((holoCoordinates directData).gram 200).dimension := by
  apply holo_shape_of_queries directData 200 2 14
    holo_representative_code200 (by decide)
  · rw [holo_signs_code200]
    decide
  · rw [holo_numbers_code200]
    decide
  · exact holo_gram_dimension002

def mixedNumbers200 : Array Nat := #[14, 146, 1228, 1704, 2180, 2656, 3336, 4016, 82, 214, 806, 1492, 1968, 2444, 2920, 3600, 4280, 938, 874, 1006, 542, 674, 610, 742, 278, 410, 346, 478]
def mixedSigns200 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code200 :
    (directData.mixedMaps[200]!.representative,
      directData.mixedMaps[200]!.pairNumbers,
      directData.mixedMaps[200]!.signs) =
        (2,mixedNumbers200,mixedSigns200) := by
  exact projection_of_list_query directData.mixedMaps 200
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers200,mixedSigns200) (by decide +kernel)

theorem mixed_representative_code200 : directData.mixedMaps[200]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers200 mixedSigns200 mixed_map_data_code200

theorem mixed_numbers_code200 : directData.mixedMaps[200]!.pairNumbers = mixedNumbers200 :=
  map_numbers_of_tuple _ 2 mixedNumbers200 mixedSigns200 mixed_map_data_code200

theorem mixed_signs_code200 : directData.mixedMaps[200]!.signs = mixedSigns200 :=
  map_signs_of_tuple _ 2 mixedNumbers200 mixedSigns200 mixed_map_data_code200

theorem mixed_dimension_code200 :
    ((mixedCoordinates directData).gram 200).dimension = 28 :=
  mixed_dimension_of_queries directData 200 2 28
    mixed_representative_code200 mixed_gram_dimension002

theorem mixed_shape_code200 :
    directData.mixedMaps[200]!.representative < 5 ∧
      directData.mixedMaps[200]!.signs.size = directData.mixedMaps[200]!.pairNumbers.size ∧
      directData.mixedMaps[200]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 200).dimension := by
  apply mixed_shape_of_queries directData 200 2 28
    mixed_representative_code200 (by decide)
  · rw [mixed_signs_code200]
    decide
  · rw [mixed_numbers_code200]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
