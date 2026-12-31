/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code195Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code195 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code195Facts.holo_dimension_code195
   digest: Exact holo_dimension_code195 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers195 : Array Nat := #[929, 1126, 1261]
def holoSigns195 : Array Int := #[1, 1, 1]

theorem holo_map_data_code195 :
    (directData.holoMaps[195]!.representative,
      directData.holoMaps[195]!.pairNumbers,
      directData.holoMaps[195]!.signs) =
        (4,holoNumbers195,holoSigns195) := by
  exact projection_of_list_query directData.holoMaps 195
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers195,holoSigns195) (by decide +kernel)

theorem holo_representative_code195 : directData.holoMaps[195]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers195 holoSigns195 holo_map_data_code195

theorem holo_numbers_code195 : directData.holoMaps[195]!.pairNumbers = holoNumbers195 :=
  map_numbers_of_tuple _ 4 holoNumbers195 holoSigns195 holo_map_data_code195

theorem holo_signs_code195 : directData.holoMaps[195]!.signs = holoSigns195 :=
  map_signs_of_tuple _ 4 holoNumbers195 holoSigns195 holo_map_data_code195

theorem holo_dimension_code195 :
    ((holoCoordinates directData).gram 195).dimension = 3 :=
  holo_dimension_of_queries directData 195 4 3
    holo_representative_code195 holo_gram_dimension004

theorem holo_shape_code195 :
    directData.holoMaps[195]!.representative < 5 ∧
      directData.holoMaps[195]!.signs.size = directData.holoMaps[195]!.pairNumbers.size ∧
      directData.holoMaps[195]!.pairNumbers.size =
        ((holoCoordinates directData).gram 195).dimension := by
  apply holo_shape_of_queries directData 195 4 3
    holo_representative_code195 (by decide)
  · rw [holo_signs_code195]
    decide
  · rw [holo_numbers_code195]
    decide
  · exact holo_gram_dimension004

def mixedNumbers195 : Array Nat := #[1049, 1316, 1514, 2702, 2900, 2963]
def mixedSigns195 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code195 :
    (directData.mixedMaps[195]!.representative,
      directData.mixedMaps[195]!.pairNumbers,
      directData.mixedMaps[195]!.signs) =
        (4,mixedNumbers195,mixedSigns195) := by
  exact projection_of_list_query directData.mixedMaps 195
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers195,mixedSigns195) (by decide +kernel)

theorem mixed_representative_code195 : directData.mixedMaps[195]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers195 mixedSigns195 mixed_map_data_code195

theorem mixed_numbers_code195 : directData.mixedMaps[195]!.pairNumbers = mixedNumbers195 :=
  map_numbers_of_tuple _ 4 mixedNumbers195 mixedSigns195 mixed_map_data_code195

theorem mixed_signs_code195 : directData.mixedMaps[195]!.signs = mixedSigns195 :=
  map_signs_of_tuple _ 4 mixedNumbers195 mixedSigns195 mixed_map_data_code195

theorem mixed_dimension_code195 :
    ((mixedCoordinates directData).gram 195).dimension = 6 :=
  mixed_dimension_of_queries directData 195 4 6
    mixed_representative_code195 mixed_gram_dimension004

theorem mixed_shape_code195 :
    directData.mixedMaps[195]!.representative < 5 ∧
      directData.mixedMaps[195]!.signs.size = directData.mixedMaps[195]!.pairNumbers.size ∧
      directData.mixedMaps[195]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 195).dimension := by
  apply mixed_shape_of_queries directData 195 4 6
    mixed_representative_code195 (by decide)
  · rw [mixed_signs_code195]
    decide
  · rw [mixed_numbers_code195]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
