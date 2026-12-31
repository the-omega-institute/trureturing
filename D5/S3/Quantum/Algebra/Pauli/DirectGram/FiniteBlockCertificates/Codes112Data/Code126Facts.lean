/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code126Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code126 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code126Facts.holo_dimension_code126
   digest: Exact holo_dimension_code126 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers126 : Array Nat := #[623, 1370, 1528]
def holoSigns126 : Array Int := #[1, 1, 1]

theorem holo_map_data_code126 :
    (directData.holoMaps[126]!.representative,
      directData.holoMaps[126]!.pairNumbers,
      directData.holoMaps[126]!.signs) =
        (4,holoNumbers126,holoSigns126) := by
  exact projection_of_list_query directData.holoMaps 126
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers126,holoSigns126) (by decide +kernel)

theorem holo_representative_code126 : directData.holoMaps[126]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers126 holoSigns126 holo_map_data_code126

theorem holo_numbers_code126 : directData.holoMaps[126]!.pairNumbers = holoNumbers126 :=
  map_numbers_of_tuple _ 4 holoNumbers126 holoSigns126 holo_map_data_code126

theorem holo_signs_code126 : directData.holoMaps[126]!.signs = holoSigns126 :=
  map_signs_of_tuple _ 4 holoNumbers126 holoSigns126 holo_map_data_code126

theorem holo_dimension_code126 :
    ((holoCoordinates directData).gram 126).dimension = 3 :=
  holo_dimension_of_queries directData 126 4 3
    holo_representative_code126 holo_gram_dimension004

theorem holo_shape_code126 :
    directData.holoMaps[126]!.representative < 5 ∧
      directData.holoMaps[126]!.signs.size = directData.holoMaps[126]!.pairNumbers.size ∧
      directData.holoMaps[126]!.pairNumbers.size =
        ((holoCoordinates directData).gram 126).dimension := by
  apply holo_shape_of_queries directData 126 4 3
    holo_representative_code126 (by decide)
  · rw [holo_signs_code126]
    decide
  · rw [holo_numbers_code126]
    decide
  · exact holo_gram_dimension004

def mixedNumbers126 : Array Nat := #[668, 1670, 1934, 3914, 4178, 4364]
def mixedSigns126 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code126 :
    (directData.mixedMaps[126]!.representative,
      directData.mixedMaps[126]!.pairNumbers,
      directData.mixedMaps[126]!.signs) =
        (4,mixedNumbers126,mixedSigns126) := by
  exact projection_of_list_query directData.mixedMaps 126
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers126,mixedSigns126) (by decide +kernel)

theorem mixed_representative_code126 : directData.mixedMaps[126]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers126 mixedSigns126 mixed_map_data_code126

theorem mixed_numbers_code126 : directData.mixedMaps[126]!.pairNumbers = mixedNumbers126 :=
  map_numbers_of_tuple _ 4 mixedNumbers126 mixedSigns126 mixed_map_data_code126

theorem mixed_signs_code126 : directData.mixedMaps[126]!.signs = mixedSigns126 :=
  map_signs_of_tuple _ 4 mixedNumbers126 mixedSigns126 mixed_map_data_code126

theorem mixed_dimension_code126 :
    ((mixedCoordinates directData).gram 126).dimension = 6 :=
  mixed_dimension_of_queries directData 126 4 6
    mixed_representative_code126 mixed_gram_dimension004

theorem mixed_shape_code126 :
    directData.mixedMaps[126]!.representative < 5 ∧
      directData.mixedMaps[126]!.signs.size = directData.mixedMaps[126]!.pairNumbers.size ∧
      directData.mixedMaps[126]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 126).dimension := by
  apply mixed_shape_of_queries directData 126 4 6
    mixed_representative_code126 (by decide)
  · rw [mixed_signs_code126]
    decide
  · rw [mixed_numbers_code126]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
