/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code095Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code095 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code095Facts.holo_dimension_code095
   digest: Exact holo_dimension_code095 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers095 : Array Nat := #[612, 1038, 1224]
def holoSigns095 : Array Int := #[1, 1, 1]

theorem holo_map_data_code095 :
    (directData.holoMaps[95]!.representative,
      directData.holoMaps[95]!.pairNumbers,
      directData.holoMaps[95]!.signs) =
        (4,holoNumbers095,holoSigns095) := by
  exact projection_of_list_query directData.holoMaps 95
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers095,holoSigns095) (by decide +kernel)

theorem holo_representative_code095 : directData.holoMaps[95]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers095 holoSigns095 holo_map_data_code095

theorem holo_numbers_code095 : directData.holoMaps[95]!.pairNumbers = holoNumbers095 :=
  map_numbers_of_tuple _ 4 holoNumbers095 holoSigns095 holo_map_data_code095

theorem holo_signs_code095 : directData.holoMaps[95]!.signs = holoSigns095 :=
  map_signs_of_tuple _ 4 holoNumbers095 holoSigns095 holo_map_data_code095

theorem holo_dimension_code095 :
    ((holoCoordinates directData).gram 95).dimension = 3 :=
  holo_dimension_of_queries directData 95 4 3
    holo_representative_code095 holo_gram_dimension004

theorem holo_shape_code095 :
    directData.holoMaps[95]!.representative < 5 ∧
      directData.holoMaps[95]!.signs.size = directData.holoMaps[95]!.pairNumbers.size ∧
      directData.holoMaps[95]!.pairNumbers.size =
        ((holoCoordinates directData).gram 95).dimension := by
  apply holo_shape_of_queries directData 95 4 3
    holo_representative_code095 (by decide)
  · rw [holo_signs_code095]
    decide
  · rw [holo_numbers_code095]
    decide
  · exact holo_gram_dimension004

def mixedNumbers095 : Array Nat := #[657, 1191, 1455, 3237, 3501, 3627]
def mixedSigns095 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code095 :
    (directData.mixedMaps[95]!.representative,
      directData.mixedMaps[95]!.pairNumbers,
      directData.mixedMaps[95]!.signs) =
        (4,mixedNumbers095,mixedSigns095) := by
  exact projection_of_list_query directData.mixedMaps 95
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers095,mixedSigns095) (by decide +kernel)

theorem mixed_representative_code095 : directData.mixedMaps[95]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers095 mixedSigns095 mixed_map_data_code095

theorem mixed_numbers_code095 : directData.mixedMaps[95]!.pairNumbers = mixedNumbers095 :=
  map_numbers_of_tuple _ 4 mixedNumbers095 mixedSigns095 mixed_map_data_code095

theorem mixed_signs_code095 : directData.mixedMaps[95]!.signs = mixedSigns095 :=
  map_signs_of_tuple _ 4 mixedNumbers095 mixedSigns095 mixed_map_data_code095

theorem mixed_dimension_code095 :
    ((mixedCoordinates directData).gram 95).dimension = 6 :=
  mixed_dimension_of_queries directData 95 4 6
    mixed_representative_code095 mixed_gram_dimension004

theorem mixed_shape_code095 :
    directData.mixedMaps[95]!.representative < 5 ∧
      directData.mixedMaps[95]!.signs.size = directData.mixedMaps[95]!.pairNumbers.size ∧
      directData.mixedMaps[95]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 95).dimension := by
  apply mixed_shape_of_queries directData 95 4 6
    mixed_representative_code095 (by decide)
  · rw [mixed_signs_code095]
    decide
  · rw [mixed_numbers_code095]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
