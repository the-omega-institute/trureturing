/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code211Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code211 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code211Facts.holo_dimension_code211
   digest: Exact holo_dimension_code211 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers211 : Array Nat := #[939, 1136, 1271]
def holoSigns211 : Array Int := #[1, 1, 1]

theorem holo_map_data_code211 :
    (directData.holoMaps[211]!.representative,
      directData.holoMaps[211]!.pairNumbers,
      directData.holoMaps[211]!.signs) =
        (4,holoNumbers211,holoSigns211) := by
  exact projection_of_list_query directData.holoMaps 211
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers211,holoSigns211) (by decide +kernel)

theorem holo_representative_code211 : directData.holoMaps[211]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers211 holoSigns211 holo_map_data_code211

theorem holo_numbers_code211 : directData.holoMaps[211]!.pairNumbers = holoNumbers211 :=
  map_numbers_of_tuple _ 4 holoNumbers211 holoSigns211 holo_map_data_code211

theorem holo_signs_code211 : directData.holoMaps[211]!.signs = holoSigns211 :=
  map_signs_of_tuple _ 4 holoNumbers211 holoSigns211 holo_map_data_code211

theorem holo_dimension_code211 :
    ((holoCoordinates directData).gram 211).dimension = 3 :=
  holo_dimension_of_queries directData 211 4 3
    holo_representative_code211 holo_gram_dimension004

theorem holo_shape_code211 :
    directData.holoMaps[211]!.representative < 5 ∧
      directData.holoMaps[211]!.signs.size = directData.holoMaps[211]!.pairNumbers.size ∧
      directData.holoMaps[211]!.pairNumbers.size =
        ((holoCoordinates directData).gram 211).dimension := by
  apply holo_shape_of_queries directData 211 4 3
    holo_representative_code211 (by decide)
  · rw [holo_signs_code211]
    decide
  · rw [holo_numbers_code211]
    decide
  · exact holo_gram_dimension004

def mixedNumbers211 : Array Nat := #[1059, 1326, 1524, 3372, 3570, 3633]
def mixedSigns211 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code211 :
    (directData.mixedMaps[211]!.representative,
      directData.mixedMaps[211]!.pairNumbers,
      directData.mixedMaps[211]!.signs) =
        (4,mixedNumbers211,mixedSigns211) := by
  exact projection_of_list_query directData.mixedMaps 211
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers211,mixedSigns211) (by decide +kernel)

theorem mixed_representative_code211 : directData.mixedMaps[211]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers211 mixedSigns211 mixed_map_data_code211

theorem mixed_numbers_code211 : directData.mixedMaps[211]!.pairNumbers = mixedNumbers211 :=
  map_numbers_of_tuple _ 4 mixedNumbers211 mixedSigns211 mixed_map_data_code211

theorem mixed_signs_code211 : directData.mixedMaps[211]!.signs = mixedSigns211 :=
  map_signs_of_tuple _ 4 mixedNumbers211 mixedSigns211 mixed_map_data_code211

theorem mixed_dimension_code211 :
    ((mixedCoordinates directData).gram 211).dimension = 6 :=
  mixed_dimension_of_queries directData 211 4 6
    mixed_representative_code211 mixed_gram_dimension004

theorem mixed_shape_code211 :
    directData.mixedMaps[211]!.representative < 5 ∧
      directData.mixedMaps[211]!.signs.size = directData.mixedMaps[211]!.pairNumbers.size ∧
      directData.mixedMaps[211]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 211).dimension := by
  apply mixed_shape_of_queries directData 211 4 6
    mixed_representative_code211 (by decide)
  · rw [mixed_signs_code211]
    decide
  · rw [mixed_numbers_code211]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
