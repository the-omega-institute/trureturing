/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code215Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code215 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code215Facts.holo_dimension_code215
   digest: Exact holo_dimension_code215 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers215 : Array Nat := #[725, 1135, 1226]
def holoSigns215 : Array Int := #[1, 1, 1]

theorem holo_map_data_code215 :
    (directData.holoMaps[215]!.representative,
      directData.holoMaps[215]!.pairNumbers,
      directData.holoMaps[215]!.signs) =
        (4,holoNumbers215,holoSigns215) := by
  exact projection_of_list_query directData.holoMaps 215
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers215,holoSigns215) (by decide +kernel)

theorem holo_representative_code215 : directData.holoMaps[215]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers215 holoSigns215 holo_map_data_code215

theorem holo_numbers_code215 : directData.holoMaps[215]!.pairNumbers = holoNumbers215 :=
  map_numbers_of_tuple _ 4 holoNumbers215 holoSigns215 holo_map_data_code215

theorem holo_signs_code215 : directData.holoMaps[215]!.signs = holoSigns215 :=
  map_signs_of_tuple _ 4 holoNumbers215 holoSigns215 holo_map_data_code215

theorem holo_dimension_code215 :
    ((holoCoordinates directData).gram 215).dimension = 3 :=
  holo_dimension_of_queries directData 215 4 3
    holo_representative_code215 holo_gram_dimension004

theorem holo_shape_code215 :
    directData.holoMaps[215]!.representative < 5 ∧
      directData.holoMaps[215]!.signs.size = directData.holoMaps[215]!.pairNumbers.size ∧
      directData.holoMaps[215]!.pairNumbers.size =
        ((holoCoordinates directData).gram 215).dimension := by
  apply holo_shape_of_queries directData 215 4 3
    holo_representative_code215 (by decide)
  · rw [holo_signs_code215]
    decide
  · rw [holo_numbers_code215]
    decide
  · exact holo_gram_dimension004

def mixedNumbers215 : Array Nat := #[791, 1325, 1457, 3371, 3503, 3629]
def mixedSigns215 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code215 :
    (directData.mixedMaps[215]!.representative,
      directData.mixedMaps[215]!.pairNumbers,
      directData.mixedMaps[215]!.signs) =
        (4,mixedNumbers215,mixedSigns215) := by
  exact projection_of_list_query directData.mixedMaps 215
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers215,mixedSigns215) (by decide +kernel)

theorem mixed_representative_code215 : directData.mixedMaps[215]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers215 mixedSigns215 mixed_map_data_code215

theorem mixed_numbers_code215 : directData.mixedMaps[215]!.pairNumbers = mixedNumbers215 :=
  map_numbers_of_tuple _ 4 mixedNumbers215 mixedSigns215 mixed_map_data_code215

theorem mixed_signs_code215 : directData.mixedMaps[215]!.signs = mixedSigns215 :=
  map_signs_of_tuple _ 4 mixedNumbers215 mixedSigns215 mixed_map_data_code215

theorem mixed_dimension_code215 :
    ((mixedCoordinates directData).gram 215).dimension = 6 :=
  mixed_dimension_of_queries directData 215 4 6
    mixed_representative_code215 mixed_gram_dimension004

theorem mixed_shape_code215 :
    directData.mixedMaps[215]!.representative < 5 ∧
      directData.mixedMaps[215]!.signs.size = directData.mixedMaps[215]!.pairNumbers.size ∧
      directData.mixedMaps[215]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 215).dimension := by
  apply mixed_shape_of_queries directData 215 4 6
    mixed_representative_code215 (by decide)
  · rw [mixed_signs_code215]
    decide
  · rw [mixed_numbers_code215]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
