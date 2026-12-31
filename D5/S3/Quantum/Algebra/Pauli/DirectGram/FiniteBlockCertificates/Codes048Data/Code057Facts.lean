/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code057Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code057 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code057Facts.holo_dimension_code057
   digest: Exact holo_dimension_code057 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers057 : Array Nat := #[122, 1593, 1628, 1666, 1699, 1362, 1041, 1871, 2059]
def holoSigns057 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code057 :
    (directData.holoMaps[57]!.representative,
      directData.holoMaps[57]!.pairNumbers,
      directData.holoMaps[57]!.signs) =
        (3,holoNumbers057,holoSigns057) := by
  exact projection_of_list_query directData.holoMaps 57
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers057,holoSigns057) (by decide +kernel)

theorem holo_representative_code057 : directData.holoMaps[57]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers057 holoSigns057 holo_map_data_code057

theorem holo_numbers_code057 : directData.holoMaps[57]!.pairNumbers = holoNumbers057 :=
  map_numbers_of_tuple _ 3 holoNumbers057 holoSigns057 holo_map_data_code057

theorem holo_signs_code057 : directData.holoMaps[57]!.signs = holoSigns057 :=
  map_signs_of_tuple _ 3 holoNumbers057 holoSigns057 holo_map_data_code057

theorem holo_dimension_code057 :
    ((holoCoordinates directData).gram 57).dimension = 9 :=
  holo_dimension_of_queries directData 57 3 9
    holo_representative_code057 holo_gram_dimension003

theorem holo_shape_code057 :
    directData.holoMaps[57]!.representative < 5 ∧
      directData.holoMaps[57]!.signs.size = directData.holoMaps[57]!.pairNumbers.size ∧
      directData.holoMaps[57]!.pairNumbers.size =
        ((holoCoordinates directData).gram 57).dimension := by
  apply holo_shape_of_queries directData 57 3 9
    holo_representative_code057 (by decide)
  · rw [holo_signs_code057]
    decide
  · rw [holo_numbers_code057]
    decide
  · exact holo_gram_dimension003

def mixedNumbers057 : Array Nat := #[123, 2058, 2124, 2194, 2260, 1662, 1194, 3180, 3246, 3316, 3382, 3753, 3702, 3642, 2612, 3140, 3932, 4460]
def mixedSigns057 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code057 :
    (directData.mixedMaps[57]!.representative,
      directData.mixedMaps[57]!.pairNumbers,
      directData.mixedMaps[57]!.signs) =
        (3,mixedNumbers057,mixedSigns057) := by
  exact projection_of_list_query directData.mixedMaps 57
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers057,mixedSigns057) (by decide +kernel)

theorem mixed_representative_code057 : directData.mixedMaps[57]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers057 mixedSigns057 mixed_map_data_code057

theorem mixed_numbers_code057 : directData.mixedMaps[57]!.pairNumbers = mixedNumbers057 :=
  map_numbers_of_tuple _ 3 mixedNumbers057 mixedSigns057 mixed_map_data_code057

theorem mixed_signs_code057 : directData.mixedMaps[57]!.signs = mixedSigns057 :=
  map_signs_of_tuple _ 3 mixedNumbers057 mixedSigns057 mixed_map_data_code057

theorem mixed_dimension_code057 :
    ((mixedCoordinates directData).gram 57).dimension = 18 :=
  mixed_dimension_of_queries directData 57 3 18
    mixed_representative_code057 mixed_gram_dimension003

theorem mixed_shape_code057 :
    directData.mixedMaps[57]!.representative < 5 ∧
      directData.mixedMaps[57]!.signs.size = directData.mixedMaps[57]!.pairNumbers.size ∧
      directData.mixedMaps[57]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 57).dimension := by
  apply mixed_shape_of_queries directData 57 3 18
    mixed_representative_code057 (by decide)
  · rw [mixed_signs_code057]
    decide
  · rw [mixed_numbers_code057]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
