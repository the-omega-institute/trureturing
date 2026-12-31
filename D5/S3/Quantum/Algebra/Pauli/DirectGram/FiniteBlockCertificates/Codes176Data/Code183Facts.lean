/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code183Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code183 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code183Facts.holo_dimension_code183
   digest: Exact holo_dimension_code183 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers183 : Array Nat := #[496, 1442, 1481]
def holoSigns183 : Array Int := #[1, 1, 1]

theorem holo_map_data_code183 :
    (directData.holoMaps[183]!.representative,
      directData.holoMaps[183]!.pairNumbers,
      directData.holoMaps[183]!.signs) =
        (4,holoNumbers183,holoSigns183) := by
  exact projection_of_list_query directData.holoMaps 183
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers183,holoSigns183) (by decide +kernel)

theorem holo_representative_code183 : directData.holoMaps[183]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers183 holoSigns183 holo_map_data_code183

theorem holo_numbers_code183 : directData.holoMaps[183]!.pairNumbers = holoNumbers183 :=
  map_numbers_of_tuple _ 4 holoNumbers183 holoSigns183 holo_map_data_code183

theorem holo_signs_code183 : directData.holoMaps[183]!.signs = holoSigns183 :=
  map_signs_of_tuple _ 4 holoNumbers183 holoSigns183 holo_map_data_code183

theorem holo_dimension_code183 :
    ((holoCoordinates directData).gram 183).dimension = 3 :=
  holo_dimension_of_queries directData 183 4 3
    holo_representative_code183 holo_gram_dimension004

theorem holo_shape_code183 :
    directData.holoMaps[183]!.representative < 5 ∧
      directData.holoMaps[183]!.signs.size = directData.holoMaps[183]!.pairNumbers.size ∧
      directData.holoMaps[183]!.pairNumbers.size =
        ((holoCoordinates directData).gram 183).dimension := by
  apply holo_shape_of_queries directData 183 4 3
    holo_representative_code183 (by decide)
  · rw [holo_signs_code183]
    decide
  · rw [holo_numbers_code183]
    decide
  · exact holo_gram_dimension004

def mixedNumbers183 : Array Nat := #[524, 1793, 1859, 3377, 3443, 3692]
def mixedSigns183 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code183 :
    (directData.mixedMaps[183]!.representative,
      directData.mixedMaps[183]!.pairNumbers,
      directData.mixedMaps[183]!.signs) =
        (4,mixedNumbers183,mixedSigns183) := by
  exact projection_of_list_query directData.mixedMaps 183
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers183,mixedSigns183) (by decide +kernel)

theorem mixed_representative_code183 : directData.mixedMaps[183]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers183 mixedSigns183 mixed_map_data_code183

theorem mixed_numbers_code183 : directData.mixedMaps[183]!.pairNumbers = mixedNumbers183 :=
  map_numbers_of_tuple _ 4 mixedNumbers183 mixedSigns183 mixed_map_data_code183

theorem mixed_signs_code183 : directData.mixedMaps[183]!.signs = mixedSigns183 :=
  map_signs_of_tuple _ 4 mixedNumbers183 mixedSigns183 mixed_map_data_code183

theorem mixed_dimension_code183 :
    ((mixedCoordinates directData).gram 183).dimension = 6 :=
  mixed_dimension_of_queries directData 183 4 6
    mixed_representative_code183 mixed_gram_dimension004

theorem mixed_shape_code183 :
    directData.mixedMaps[183]!.representative < 5 ∧
      directData.mixedMaps[183]!.signs.size = directData.mixedMaps[183]!.pairNumbers.size ∧
      directData.mixedMaps[183]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 183).dimension := by
  apply mixed_shape_of_queries directData 183 4 6
    mixed_representative_code183 (by decide)
  · rw [mixed_signs_code183]
    decide
  · rw [mixed_numbers_code183]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
