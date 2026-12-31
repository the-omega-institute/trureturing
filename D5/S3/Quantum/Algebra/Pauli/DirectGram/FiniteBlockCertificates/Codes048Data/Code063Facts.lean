/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code063Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code063 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code063Facts.holo_dimension_code063
   digest: Exact holo_dimension_code063 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers063 : Array Nat := #[375, 1359, 1479]
def holoSigns063 : Array Int := #[1, 1, 1]

theorem holo_map_data_code063 :
    (directData.holoMaps[63]!.representative,
      directData.holoMaps[63]!.pairNumbers,
      directData.holoMaps[63]!.signs) =
        (4,holoNumbers063,holoSigns063) := by
  exact projection_of_list_query directData.holoMaps 63
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers063,holoSigns063) (by decide +kernel)

theorem holo_representative_code063 : directData.holoMaps[63]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers063 holoSigns063 holo_map_data_code063

theorem holo_numbers_code063 : directData.holoMaps[63]!.pairNumbers = holoNumbers063 :=
  map_numbers_of_tuple _ 4 holoNumbers063 holoSigns063 holo_map_data_code063

theorem holo_signs_code063 : directData.holoMaps[63]!.signs = holoSigns063 :=
  map_signs_of_tuple _ 4 holoNumbers063 holoSigns063 holo_map_data_code063

theorem holo_dimension_code063 :
    ((holoCoordinates directData).gram 63).dimension = 3 :=
  holo_dimension_of_queries directData 63 4 3
    holo_representative_code063 holo_gram_dimension004

theorem holo_shape_code063 :
    directData.holoMaps[63]!.representative < 5 ∧
      directData.holoMaps[63]!.signs.size = directData.holoMaps[63]!.pairNumbers.size ∧
      directData.holoMaps[63]!.pairNumbers.size =
        ((holoCoordinates directData).gram 63).dimension := by
  apply holo_shape_of_queries directData 63 4 3
    holo_representative_code063 (by decide)
  · rw [holo_signs_code063]
    decide
  · rw [holo_numbers_code063]
    decide
  · exact holo_gram_dimension004

def mixedNumbers063 : Array Nat := #[390, 1659, 1857, 3243, 3441, 3690]
def mixedSigns063 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code063 :
    (directData.mixedMaps[63]!.representative,
      directData.mixedMaps[63]!.pairNumbers,
      directData.mixedMaps[63]!.signs) =
        (4,mixedNumbers063,mixedSigns063) := by
  exact projection_of_list_query directData.mixedMaps 63
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers063,mixedSigns063) (by decide +kernel)

theorem mixed_representative_code063 : directData.mixedMaps[63]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers063 mixedSigns063 mixed_map_data_code063

theorem mixed_numbers_code063 : directData.mixedMaps[63]!.pairNumbers = mixedNumbers063 :=
  map_numbers_of_tuple _ 4 mixedNumbers063 mixedSigns063 mixed_map_data_code063

theorem mixed_signs_code063 : directData.mixedMaps[63]!.signs = mixedSigns063 :=
  map_signs_of_tuple _ 4 mixedNumbers063 mixedSigns063 mixed_map_data_code063

theorem mixed_dimension_code063 :
    ((mixedCoordinates directData).gram 63).dimension = 6 :=
  mixed_dimension_of_queries directData 63 4 6
    mixed_representative_code063 mixed_gram_dimension004

theorem mixed_shape_code063 :
    directData.mixedMaps[63]!.representative < 5 ∧
      directData.mixedMaps[63]!.signs.size = directData.mixedMaps[63]!.pairNumbers.size ∧
      directData.mixedMaps[63]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 63).dimension := by
  apply mixed_shape_of_queries directData 63 4 6
    mixed_representative_code063 (by decide)
  · rw [mixed_signs_code063]
    decide
  · rw [mixed_numbers_code063]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
