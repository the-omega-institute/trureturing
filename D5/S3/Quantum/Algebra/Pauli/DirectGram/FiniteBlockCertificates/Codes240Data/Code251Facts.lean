/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code251Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code251 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240Data/Code251Facts.holo_dimension_code251
   digest: Exact holo_dimension_code251 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers251 : Array Nat := #[888, 1403, 1557]
def holoSigns251 : Array Int := #[1, 1, 1]

theorem holo_map_data_code251 :
    (directData.holoMaps[251]!.representative,
      directData.holoMaps[251]!.pairNumbers,
      directData.holoMaps[251]!.signs) =
        (4,holoNumbers251,holoSigns251) := by
  exact projection_of_list_query directData.holoMaps 251
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers251,holoSigns251) (by decide +kernel)

theorem holo_representative_code251 : directData.holoMaps[251]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers251 holoSigns251 holo_map_data_code251

theorem holo_numbers_code251 : directData.holoMaps[251]!.pairNumbers = holoNumbers251 :=
  map_numbers_of_tuple _ 4 holoNumbers251 holoSigns251 holo_map_data_code251

theorem holo_signs_code251 : directData.holoMaps[251]!.signs = holoSigns251 :=
  map_signs_of_tuple _ 4 holoNumbers251 holoSigns251 holo_map_data_code251

theorem holo_dimension_code251 :
    ((holoCoordinates directData).gram 251).dimension = 3 :=
  holo_dimension_of_queries directData 251 4 3
    holo_representative_code251 holo_gram_dimension004

theorem holo_shape_code251 :
    directData.holoMaps[251]!.representative < 5 ∧
      directData.holoMaps[251]!.signs.size = directData.holoMaps[251]!.pairNumbers.size ∧
      directData.holoMaps[251]!.pairNumbers.size =
        ((holoCoordinates directData).gram 251).dimension := by
  apply holo_shape_of_queries directData 251 4 3
    holo_representative_code251 (by decide)
  · rw [holo_signs_code251]
    decide
  · rw [holo_numbers_code251]
    decide
  · exact holo_gram_dimension004

def mixedNumbers251 : Array Nat := #[993, 1728, 1992, 3312, 3576, 3699]
def mixedSigns251 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code251 :
    (directData.mixedMaps[251]!.representative,
      directData.mixedMaps[251]!.pairNumbers,
      directData.mixedMaps[251]!.signs) =
        (4,mixedNumbers251,mixedSigns251) := by
  exact projection_of_list_query directData.mixedMaps 251
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers251,mixedSigns251) (by decide +kernel)

theorem mixed_representative_code251 : directData.mixedMaps[251]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers251 mixedSigns251 mixed_map_data_code251

theorem mixed_numbers_code251 : directData.mixedMaps[251]!.pairNumbers = mixedNumbers251 :=
  map_numbers_of_tuple _ 4 mixedNumbers251 mixedSigns251 mixed_map_data_code251

theorem mixed_signs_code251 : directData.mixedMaps[251]!.signs = mixedSigns251 :=
  map_signs_of_tuple _ 4 mixedNumbers251 mixedSigns251 mixed_map_data_code251

theorem mixed_dimension_code251 :
    ((mixedCoordinates directData).gram 251).dimension = 6 :=
  mixed_dimension_of_queries directData 251 4 6
    mixed_representative_code251 mixed_gram_dimension004

theorem mixed_shape_code251 :
    directData.mixedMaps[251]!.representative < 5 ∧
      directData.mixedMaps[251]!.signs.size = directData.mixedMaps[251]!.pairNumbers.size ∧
      directData.mixedMaps[251]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 251).dimension := by
  apply mixed_shape_of_queries directData 251 4 6
    mixed_representative_code251 (by decide)
  · rw [mixed_signs_code251]
    decide
  · rw [mixed_numbers_code251]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes240Data
