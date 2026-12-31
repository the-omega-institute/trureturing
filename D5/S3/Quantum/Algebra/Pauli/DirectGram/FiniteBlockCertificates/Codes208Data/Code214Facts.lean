/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code214Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code214 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code214Facts.holo_dimension_code214
   digest: Exact holo_dimension_code214 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers214 : Array Nat := #[735, 1145, 1236]
def holoSigns214 : Array Int := #[1, 1, 1]

theorem holo_map_data_code214 :
    (directData.holoMaps[214]!.representative,
      directData.holoMaps[214]!.pairNumbers,
      directData.holoMaps[214]!.signs) =
        (4,holoNumbers214,holoSigns214) := by
  exact projection_of_list_query directData.holoMaps 214
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers214,holoSigns214) (by decide +kernel)

theorem holo_representative_code214 : directData.holoMaps[214]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers214 holoSigns214 holo_map_data_code214

theorem holo_numbers_code214 : directData.holoMaps[214]!.pairNumbers = holoNumbers214 :=
  map_numbers_of_tuple _ 4 holoNumbers214 holoSigns214 holo_map_data_code214

theorem holo_signs_code214 : directData.holoMaps[214]!.signs = holoSigns214 :=
  map_signs_of_tuple _ 4 holoNumbers214 holoSigns214 holo_map_data_code214

theorem holo_dimension_code214 :
    ((holoCoordinates directData).gram 214).dimension = 3 :=
  holo_dimension_of_queries directData 214 4 3
    holo_representative_code214 holo_gram_dimension004

theorem holo_shape_code214 :
    directData.holoMaps[214]!.representative < 5 ∧
      directData.holoMaps[214]!.signs.size = directData.holoMaps[214]!.pairNumbers.size ∧
      directData.holoMaps[214]!.pairNumbers.size =
        ((holoCoordinates directData).gram 214).dimension := by
  apply holo_shape_of_queries directData 214 4 3
    holo_representative_code214 (by decide)
  · rw [holo_signs_code214]
    decide
  · rw [holo_numbers_code214]
    decide
  · exact holo_gram_dimension004

def mixedNumbers214 : Array Nat := #[801, 1335, 1467, 4041, 4173, 4299]
def mixedSigns214 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code214 :
    (directData.mixedMaps[214]!.representative,
      directData.mixedMaps[214]!.pairNumbers,
      directData.mixedMaps[214]!.signs) =
        (4,mixedNumbers214,mixedSigns214) := by
  exact projection_of_list_query directData.mixedMaps 214
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers214,mixedSigns214) (by decide +kernel)

theorem mixed_representative_code214 : directData.mixedMaps[214]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers214 mixedSigns214 mixed_map_data_code214

theorem mixed_numbers_code214 : directData.mixedMaps[214]!.pairNumbers = mixedNumbers214 :=
  map_numbers_of_tuple _ 4 mixedNumbers214 mixedSigns214 mixed_map_data_code214

theorem mixed_signs_code214 : directData.mixedMaps[214]!.signs = mixedSigns214 :=
  map_signs_of_tuple _ 4 mixedNumbers214 mixedSigns214 mixed_map_data_code214

theorem mixed_dimension_code214 :
    ((mixedCoordinates directData).gram 214).dimension = 6 :=
  mixed_dimension_of_queries directData 214 4 6
    mixed_representative_code214 mixed_gram_dimension004

theorem mixed_shape_code214 :
    directData.mixedMaps[214]!.representative < 5 ∧
      directData.mixedMaps[214]!.signs.size = directData.mixedMaps[214]!.pairNumbers.size ∧
      directData.mixedMaps[214]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 214).dimension := by
  apply mixed_shape_of_queries directData 214 4 6
    mixed_representative_code214 (by decide)
  · rw [mixed_signs_code214]
    decide
  · rw [mixed_numbers_code214]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
