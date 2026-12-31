/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code246Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code246 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code246Facts.holo_dimension_code246
   digest: Exact holo_dimension_code246 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers246 : Array Nat := #[736, 1453, 1530]
def holoSigns246 : Array Int := #[1, 1, 1]

theorem holo_map_data_code246 :
    (directData.holoMaps[246]!.representative,
      directData.holoMaps[246]!.pairNumbers,
      directData.holoMaps[246]!.signs) =
        (4,holoNumbers246,holoSigns246) := by
  exact projection_of_list_query directData.holoMaps 246
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers246,holoSigns246) (by decide +kernel)

theorem holo_representative_code246 : directData.holoMaps[246]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers246 holoSigns246 holo_map_data_code246

theorem holo_numbers_code246 : directData.holoMaps[246]!.pairNumbers = holoNumbers246 :=
  map_numbers_of_tuple _ 4 holoNumbers246 holoSigns246 holo_map_data_code246

theorem holo_signs_code246 : directData.holoMaps[246]!.signs = holoSigns246 :=
  map_signs_of_tuple _ 4 holoNumbers246 holoSigns246 holo_map_data_code246

theorem holo_dimension_code246 :
    ((holoCoordinates directData).gram 246).dimension = 3 :=
  holo_dimension_of_queries directData 246 4 3
    holo_representative_code246 holo_gram_dimension004

theorem holo_shape_code246 :
    directData.holoMaps[246]!.representative < 5 ∧
      directData.holoMaps[246]!.signs.size = directData.holoMaps[246]!.pairNumbers.size ∧
      directData.holoMaps[246]!.pairNumbers.size =
        ((holoCoordinates directData).gram 246).dimension := by
  apply holo_shape_of_queries directData 246 4 3
    holo_representative_code246 (by decide)
  · rw [holo_signs_code246]
    decide
  · rw [holo_numbers_code246]
    decide
  · exact holo_gram_dimension004

def mixedNumbers246 : Array Nat := #[802, 1804, 1936, 4048, 4180, 4366]
def mixedSigns246 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code246 :
    (directData.mixedMaps[246]!.representative,
      directData.mixedMaps[246]!.pairNumbers,
      directData.mixedMaps[246]!.signs) =
        (4,mixedNumbers246,mixedSigns246) := by
  exact projection_of_list_query directData.mixedMaps 246
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers246,mixedSigns246) (by decide +kernel)

theorem mixed_representative_code246 : directData.mixedMaps[246]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers246 mixedSigns246 mixed_map_data_code246

theorem mixed_numbers_code246 : directData.mixedMaps[246]!.pairNumbers = mixedNumbers246 :=
  map_numbers_of_tuple _ 4 mixedNumbers246 mixedSigns246 mixed_map_data_code246

theorem mixed_signs_code246 : directData.mixedMaps[246]!.signs = mixedSigns246 :=
  map_signs_of_tuple _ 4 mixedNumbers246 mixedSigns246 mixed_map_data_code246

theorem mixed_dimension_code246 :
    ((mixedCoordinates directData).gram 246).dimension = 6 :=
  mixed_dimension_of_queries directData 246 4 6
    mixed_representative_code246 mixed_gram_dimension004

theorem mixed_shape_code246 :
    directData.mixedMaps[246]!.representative < 5 ∧
      directData.mixedMaps[246]!.signs.size = directData.mixedMaps[246]!.pairNumbers.size ∧
      directData.mixedMaps[246]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 246).dimension := by
  apply mixed_shape_of_queries directData 246 4 6
    mixed_representative_code246 (by decide)
  · rw [mixed_signs_code246]
    decide
  · rw [mixed_numbers_code246]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
