/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code121Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code121 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code121Facts.holo_dimension_code121
   digest: Exact holo_dimension_code121 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers121 : Array Nat := #[836, 1634, 1794]
def holoSigns121 : Array Int := #[1, 1, 1]

theorem holo_map_data_code121 :
    (directData.holoMaps[121]!.representative,
      directData.holoMaps[121]!.pairNumbers,
      directData.holoMaps[121]!.signs) =
        (4,holoNumbers121,holoSigns121) := by
  exact projection_of_list_query directData.holoMaps 121
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers121,holoSigns121) (by decide +kernel)

theorem holo_representative_code121 : directData.holoMaps[121]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers121 holoSigns121 holo_map_data_code121

theorem holo_numbers_code121 : directData.holoMaps[121]!.pairNumbers = holoNumbers121 :=
  map_numbers_of_tuple _ 4 holoNumbers121 holoSigns121 holo_map_data_code121

theorem holo_signs_code121 : directData.holoMaps[121]!.signs = holoSigns121 :=
  map_signs_of_tuple _ 4 holoNumbers121 holoSigns121 holo_map_data_code121

theorem holo_dimension_code121 :
    ((holoCoordinates directData).gram 121).dimension = 3 :=
  holo_dimension_of_queries directData 121 4 3
    holo_representative_code121 holo_gram_dimension004

theorem holo_shape_code121 :
    directData.holoMaps[121]!.representative < 5 ∧
      directData.holoMaps[121]!.signs.size = directData.holoMaps[121]!.pairNumbers.size ∧
      directData.holoMaps[121]!.pairNumbers.size =
        ((holoCoordinates directData).gram 121).dimension := by
  apply holo_shape_of_queries directData 121 4 3
    holo_representative_code121 (by decide)
  · rw [holo_signs_code121]
    decide
  · rw [holo_numbers_code121]
    decide
  · exact holo_gram_dimension004

def mixedNumbers121 : Array Nat := #[927, 2130, 2460, 3252, 3582, 3765]
def mixedSigns121 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code121 :
    (directData.mixedMaps[121]!.representative,
      directData.mixedMaps[121]!.pairNumbers,
      directData.mixedMaps[121]!.signs) =
        (4,mixedNumbers121,mixedSigns121) := by
  exact projection_of_list_query directData.mixedMaps 121
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers121,mixedSigns121) (by decide +kernel)

theorem mixed_representative_code121 : directData.mixedMaps[121]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers121 mixedSigns121 mixed_map_data_code121

theorem mixed_numbers_code121 : directData.mixedMaps[121]!.pairNumbers = mixedNumbers121 :=
  map_numbers_of_tuple _ 4 mixedNumbers121 mixedSigns121 mixed_map_data_code121

theorem mixed_signs_code121 : directData.mixedMaps[121]!.signs = mixedSigns121 :=
  map_signs_of_tuple _ 4 mixedNumbers121 mixedSigns121 mixed_map_data_code121

theorem mixed_dimension_code121 :
    ((mixedCoordinates directData).gram 121).dimension = 6 :=
  mixed_dimension_of_queries directData 121 4 6
    mixed_representative_code121 mixed_gram_dimension004

theorem mixed_shape_code121 :
    directData.mixedMaps[121]!.representative < 5 ∧
      directData.mixedMaps[121]!.signs.size = directData.mixedMaps[121]!.pairNumbers.size ∧
      directData.mixedMaps[121]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 121).dimension := by
  apply mixed_shape_of_queries directData 121 4 6
    mixed_representative_code121 (by decide)
  · rw [mixed_signs_code121]
    decide
  · rw [mixed_numbers_code121]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
