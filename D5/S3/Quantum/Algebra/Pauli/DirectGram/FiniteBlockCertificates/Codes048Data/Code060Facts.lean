/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code060Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code060 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code060Facts.holo_dimension_code060
   digest: Exact holo_dimension_code060 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers060 : Array Nat := #[386, 1642, 1741]
def holoSigns060 : Array Int := #[1, 1, 1]

theorem holo_map_data_code060 :
    (directData.holoMaps[60]!.representative,
      directData.holoMaps[60]!.pairNumbers,
      directData.holoMaps[60]!.signs) =
        (4,holoNumbers060,holoSigns060) := by
  exact projection_of_list_query directData.holoMaps 60
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers060,holoSigns060) (by decide +kernel)

theorem holo_representative_code060 : directData.holoMaps[60]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers060 holoSigns060 holo_map_data_code060

theorem holo_numbers_code060 : directData.holoMaps[60]!.pairNumbers = holoNumbers060 :=
  map_numbers_of_tuple _ 4 holoNumbers060 holoSigns060 holo_map_data_code060

theorem holo_signs_code060 : directData.holoMaps[60]!.signs = holoSigns060 :=
  map_signs_of_tuple _ 4 holoNumbers060 holoSigns060 holo_map_data_code060

theorem holo_dimension_code060 :
    ((holoCoordinates directData).gram 60).dimension = 3 :=
  holo_dimension_of_queries directData 60 4 3
    holo_representative_code060 holo_gram_dimension004

theorem holo_shape_code060 :
    directData.holoMaps[60]!.representative < 5 ∧
      directData.holoMaps[60]!.signs.size = directData.holoMaps[60]!.pairNumbers.size ∧
      directData.holoMaps[60]!.pairNumbers.size =
        ((holoCoordinates directData).gram 60).dimension := by
  apply holo_shape_of_queries directData 60 4 3
    holo_representative_code060 (by decide)
  · rw [holo_signs_code060]
    decide
  · rw [holo_numbers_code060]
    decide
  · exact holo_gram_dimension004

def mixedNumbers060 : Array Nat := #[401, 2138, 2336, 3920, 4118, 4427]
def mixedSigns060 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code060 :
    (directData.mixedMaps[60]!.representative,
      directData.mixedMaps[60]!.pairNumbers,
      directData.mixedMaps[60]!.signs) =
        (4,mixedNumbers060,mixedSigns060) := by
  exact projection_of_list_query directData.mixedMaps 60
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers060,mixedSigns060) (by decide +kernel)

theorem mixed_representative_code060 : directData.mixedMaps[60]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers060 mixedSigns060 mixed_map_data_code060

theorem mixed_numbers_code060 : directData.mixedMaps[60]!.pairNumbers = mixedNumbers060 :=
  map_numbers_of_tuple _ 4 mixedNumbers060 mixedSigns060 mixed_map_data_code060

theorem mixed_signs_code060 : directData.mixedMaps[60]!.signs = mixedSigns060 :=
  map_signs_of_tuple _ 4 mixedNumbers060 mixedSigns060 mixed_map_data_code060

theorem mixed_dimension_code060 :
    ((mixedCoordinates directData).gram 60).dimension = 6 :=
  mixed_dimension_of_queries directData 60 4 6
    mixed_representative_code060 mixed_gram_dimension004

theorem mixed_shape_code060 :
    directData.mixedMaps[60]!.representative < 5 ∧
      directData.mixedMaps[60]!.signs.size = directData.mixedMaps[60]!.pairNumbers.size ∧
      directData.mixedMaps[60]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 60).dimension := by
  apply mixed_shape_of_queries directData 60 4 6
    mixed_representative_code060 (by decide)
  · rw [mixed_signs_code060]
    decide
  · rw [mixed_numbers_code060]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
