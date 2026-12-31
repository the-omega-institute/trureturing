/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code123Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code123 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code123Facts.holo_dimension_code123
   digest: Exact holo_dimension_code123 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers123 : Array Nat := #[835, 1361, 1556]
def holoSigns123 : Array Int := #[1, 1, 1]

theorem holo_map_data_code123 :
    (directData.holoMaps[123]!.representative,
      directData.holoMaps[123]!.pairNumbers,
      directData.holoMaps[123]!.signs) =
        (4,holoNumbers123,holoSigns123) := by
  exact projection_of_list_query directData.holoMaps 123
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers123,holoSigns123) (by decide +kernel)

theorem holo_representative_code123 : directData.holoMaps[123]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers123 holoSigns123 holo_map_data_code123

theorem holo_numbers_code123 : directData.holoMaps[123]!.pairNumbers = holoNumbers123 :=
  map_numbers_of_tuple _ 4 holoNumbers123 holoSigns123 holo_map_data_code123

theorem holo_signs_code123 : directData.holoMaps[123]!.signs = holoSigns123 :=
  map_signs_of_tuple _ 4 holoNumbers123 holoSigns123 holo_map_data_code123

theorem holo_dimension_code123 :
    ((holoCoordinates directData).gram 123).dimension = 3 :=
  holo_dimension_of_queries directData 123 4 3
    holo_representative_code123 holo_gram_dimension004

theorem holo_shape_code123 :
    directData.holoMaps[123]!.representative < 5 ∧
      directData.holoMaps[123]!.signs.size = directData.holoMaps[123]!.pairNumbers.size ∧
      directData.holoMaps[123]!.pairNumbers.size =
        ((holoCoordinates directData).gram 123).dimension := by
  apply holo_shape_of_queries directData 123 4 3
    holo_representative_code123 (by decide)
  · rw [holo_signs_code123]
    decide
  · rw [holo_numbers_code123]
    decide
  · exact holo_gram_dimension004

def mixedNumbers123 : Array Nat := #[926, 1661, 1991, 3245, 3575, 3698]
def mixedSigns123 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code123 :
    (directData.mixedMaps[123]!.representative,
      directData.mixedMaps[123]!.pairNumbers,
      directData.mixedMaps[123]!.signs) =
        (4,mixedNumbers123,mixedSigns123) := by
  exact projection_of_list_query directData.mixedMaps 123
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers123,mixedSigns123) (by decide +kernel)

theorem mixed_representative_code123 : directData.mixedMaps[123]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers123 mixedSigns123 mixed_map_data_code123

theorem mixed_numbers_code123 : directData.mixedMaps[123]!.pairNumbers = mixedNumbers123 :=
  map_numbers_of_tuple _ 4 mixedNumbers123 mixedSigns123 mixed_map_data_code123

theorem mixed_signs_code123 : directData.mixedMaps[123]!.signs = mixedSigns123 :=
  map_signs_of_tuple _ 4 mixedNumbers123 mixedSigns123 mixed_map_data_code123

theorem mixed_dimension_code123 :
    ((mixedCoordinates directData).gram 123).dimension = 6 :=
  mixed_dimension_of_queries directData 123 4 6
    mixed_representative_code123 mixed_gram_dimension004

theorem mixed_shape_code123 :
    directData.mixedMaps[123]!.representative < 5 ∧
      directData.mixedMaps[123]!.signs.size = directData.mixedMaps[123]!.pairNumbers.size ∧
      directData.mixedMaps[123]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 123).dimension := by
  apply mixed_shape_of_queries directData 123 4 6
    mixed_representative_code123 (by decide)
  · rw [mixed_signs_code123]
    decide
  · rw [mixed_numbers_code123]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
