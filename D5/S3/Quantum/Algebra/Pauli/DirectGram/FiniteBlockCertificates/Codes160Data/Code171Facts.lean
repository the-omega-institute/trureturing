/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code171Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code171 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code171Facts.holo_dimension_code171
   digest: Exact holo_dimension_code171 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers171 : Array Nat := #[176, 1304, 1387, 1348, 1429, 1081, 1660, 2123, 2204]
def holoSigns171 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code171 :
    (directData.holoMaps[171]!.representative,
      directData.holoMaps[171]!.pairNumbers,
      directData.holoMaps[171]!.signs) =
        (3,holoNumbers171,holoSigns171) := by
  exact projection_of_list_query directData.holoMaps 171
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers171,holoSigns171) (by decide +kernel)

theorem holo_representative_code171 : directData.holoMaps[171]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers171 holoSigns171 holo_map_data_code171

theorem holo_numbers_code171 : directData.holoMaps[171]!.pairNumbers = holoNumbers171 :=
  map_numbers_of_tuple _ 3 holoNumbers171 holoSigns171 holo_map_data_code171

theorem holo_signs_code171 : directData.holoMaps[171]!.signs = holoSigns171 :=
  map_signs_of_tuple _ 3 holoNumbers171 holoSigns171 holo_map_data_code171

theorem holo_dimension_code171 :
    ((holoCoordinates directData).gram 171).dimension = 9 :=
  holo_dimension_of_queries directData 171 3 9
    holo_representative_code171 holo_gram_dimension003

theorem holo_shape_code171 :
    directData.holoMaps[171]!.representative < 5 ∧
      directData.holoMaps[171]!.signs.size = directData.holoMaps[171]!.pairNumbers.size ∧
      directData.holoMaps[171]!.pairNumbers.size =
        ((holoCoordinates directData).gram 171).dimension := by
  apply holo_shape_of_queries directData 171 3 9
    holo_representative_code171 (by decide)
  · rw [holo_signs_code171]
    decide
  · rw [holo_numbers_code171]
    decide
  · exact holo_gram_dimension003

def mixedNumbers171 : Array Nat := #[179, 1580, 1712, 1648, 1780, 1252, 2188, 2504, 2636, 2572, 2704, 3017, 2980, 3100, 3348, 3744, 4008, 4404]
def mixedSigns171 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code171 :
    (directData.mixedMaps[171]!.representative,
      directData.mixedMaps[171]!.pairNumbers,
      directData.mixedMaps[171]!.signs) =
        (3,mixedNumbers171,mixedSigns171) := by
  exact projection_of_list_query directData.mixedMaps 171
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers171,mixedSigns171) (by decide +kernel)

theorem mixed_representative_code171 : directData.mixedMaps[171]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers171 mixedSigns171 mixed_map_data_code171

theorem mixed_numbers_code171 : directData.mixedMaps[171]!.pairNumbers = mixedNumbers171 :=
  map_numbers_of_tuple _ 3 mixedNumbers171 mixedSigns171 mixed_map_data_code171

theorem mixed_signs_code171 : directData.mixedMaps[171]!.signs = mixedSigns171 :=
  map_signs_of_tuple _ 3 mixedNumbers171 mixedSigns171 mixed_map_data_code171

theorem mixed_dimension_code171 :
    ((mixedCoordinates directData).gram 171).dimension = 18 :=
  mixed_dimension_of_queries directData 171 3 18
    mixed_representative_code171 mixed_gram_dimension003

theorem mixed_shape_code171 :
    directData.mixedMaps[171]!.representative < 5 ∧
      directData.mixedMaps[171]!.signs.size = directData.mixedMaps[171]!.pairNumbers.size ∧
      directData.mixedMaps[171]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 171).dimension := by
  apply mixed_shape_of_queries directData 171 3 18
    mixed_representative_code171 (by decide)
  · rw [mixed_signs_code171]
    decide
  · rw [mixed_numbers_code171]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
