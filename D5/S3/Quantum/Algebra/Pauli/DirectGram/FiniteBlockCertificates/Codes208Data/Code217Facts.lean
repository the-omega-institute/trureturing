/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code217Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code217 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code217Facts.holo_dimension_code217
   digest: Exact holo_dimension_code217 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers217 : Array Nat := #[184, 775, 880, 830, 933, 666, 433, 1896, 1994]
def holoSigns217 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code217 :
    (directData.holoMaps[217]!.representative,
      directData.holoMaps[217]!.pairNumbers,
      directData.holoMaps[217]!.signs) =
        (3,holoNumbers217,holoSigns217) := by
  exact projection_of_list_query directData.holoMaps 217
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers217,holoSigns217) (by decide +kernel)

theorem holo_representative_code217 : directData.holoMaps[217]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers217 holoSigns217 holo_map_data_code217

theorem holo_numbers_code217 : directData.holoMaps[217]!.pairNumbers = holoNumbers217 :=
  map_numbers_of_tuple _ 3 holoNumbers217 holoSigns217 holo_map_data_code217

theorem holo_signs_code217 : directData.holoMaps[217]!.signs = holoSigns217 :=
  map_signs_of_tuple _ 3 holoNumbers217 holoSigns217 holo_map_data_code217

theorem holo_dimension_code217 :
    ((holoCoordinates directData).gram 217).dimension = 9 :=
  holo_dimension_of_queries directData 217 3 9
    holo_representative_code217 holo_gram_dimension003

theorem holo_shape_code217 :
    directData.holoMaps[217]!.representative < 5 ∧
      directData.holoMaps[217]!.signs.size = directData.holoMaps[217]!.pairNumbers.size ∧
      directData.holoMaps[217]!.pairNumbers.size =
        ((holoCoordinates directData).gram 217).dimension := by
  apply holo_shape_of_queries directData 217 3 9
    holo_representative_code217 (by decide)
  · rw [holo_signs_code217]
    decide
  · rw [holo_numbers_code217]
    decide
  · exact holo_gram_dimension003

def mixedNumbers217 : Array Nat := #[187, 853, 985, 921, 1053, 721, 454, 3163, 3295, 3231, 3363, 3553, 3490, 3427, 2676, 2940, 3996, 4260]
def mixedSigns217 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code217 :
    (directData.mixedMaps[217]!.representative,
      directData.mixedMaps[217]!.pairNumbers,
      directData.mixedMaps[217]!.signs) =
        (3,mixedNumbers217,mixedSigns217) := by
  exact projection_of_list_query directData.mixedMaps 217
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers217,mixedSigns217) (by decide +kernel)

theorem mixed_representative_code217 : directData.mixedMaps[217]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers217 mixedSigns217 mixed_map_data_code217

theorem mixed_numbers_code217 : directData.mixedMaps[217]!.pairNumbers = mixedNumbers217 :=
  map_numbers_of_tuple _ 3 mixedNumbers217 mixedSigns217 mixed_map_data_code217

theorem mixed_signs_code217 : directData.mixedMaps[217]!.signs = mixedSigns217 :=
  map_signs_of_tuple _ 3 mixedNumbers217 mixedSigns217 mixed_map_data_code217

theorem mixed_dimension_code217 :
    ((mixedCoordinates directData).gram 217).dimension = 18 :=
  mixed_dimension_of_queries directData 217 3 18
    mixed_representative_code217 mixed_gram_dimension003

theorem mixed_shape_code217 :
    directData.mixedMaps[217]!.representative < 5 ∧
      directData.mixedMaps[217]!.signs.size = directData.mixedMaps[217]!.pairNumbers.size ∧
      directData.mixedMaps[217]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 217).dimension := by
  apply mixed_shape_of_queries directData 217 3 18
    mixed_representative_code217 (by decide)
  · rw [mixed_signs_code217]
    decide
  · rw [mixed_numbers_code217]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
