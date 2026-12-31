/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code094Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code094 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code094Facts.holo_dimension_code094
   digest: Exact holo_dimension_code094 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers094 : Array Nat := #[622, 1048, 1234]
def holoSigns094 : Array Int := #[1, 1, 1]

theorem holo_map_data_code094 :
    (directData.holoMaps[94]!.representative,
      directData.holoMaps[94]!.pairNumbers,
      directData.holoMaps[94]!.signs) =
        (4,holoNumbers094,holoSigns094) := by
  exact projection_of_list_query directData.holoMaps 94
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers094,holoSigns094) (by decide +kernel)

theorem holo_representative_code094 : directData.holoMaps[94]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers094 holoSigns094 holo_map_data_code094

theorem holo_numbers_code094 : directData.holoMaps[94]!.pairNumbers = holoNumbers094 :=
  map_numbers_of_tuple _ 4 holoNumbers094 holoSigns094 holo_map_data_code094

theorem holo_signs_code094 : directData.holoMaps[94]!.signs = holoSigns094 :=
  map_signs_of_tuple _ 4 holoNumbers094 holoSigns094 holo_map_data_code094

theorem holo_dimension_code094 :
    ((holoCoordinates directData).gram 94).dimension = 3 :=
  holo_dimension_of_queries directData 94 4 3
    holo_representative_code094 holo_gram_dimension004

theorem holo_shape_code094 :
    directData.holoMaps[94]!.representative < 5 ∧
      directData.holoMaps[94]!.signs.size = directData.holoMaps[94]!.pairNumbers.size ∧
      directData.holoMaps[94]!.pairNumbers.size =
        ((holoCoordinates directData).gram 94).dimension := by
  apply holo_shape_of_queries directData 94 4 3
    holo_representative_code094 (by decide)
  · rw [holo_signs_code094]
    decide
  · rw [holo_numbers_code094]
    decide
  · exact holo_gram_dimension004

def mixedNumbers094 : Array Nat := #[667, 1201, 1465, 3907, 4171, 4297]
def mixedSigns094 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code094 :
    (directData.mixedMaps[94]!.representative,
      directData.mixedMaps[94]!.pairNumbers,
      directData.mixedMaps[94]!.signs) =
        (4,mixedNumbers094,mixedSigns094) := by
  exact projection_of_list_query directData.mixedMaps 94
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers094,mixedSigns094) (by decide +kernel)

theorem mixed_representative_code094 : directData.mixedMaps[94]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers094 mixedSigns094 mixed_map_data_code094

theorem mixed_numbers_code094 : directData.mixedMaps[94]!.pairNumbers = mixedNumbers094 :=
  map_numbers_of_tuple _ 4 mixedNumbers094 mixedSigns094 mixed_map_data_code094

theorem mixed_signs_code094 : directData.mixedMaps[94]!.signs = mixedSigns094 :=
  map_signs_of_tuple _ 4 mixedNumbers094 mixedSigns094 mixed_map_data_code094

theorem mixed_dimension_code094 :
    ((mixedCoordinates directData).gram 94).dimension = 6 :=
  mixed_dimension_of_queries directData 94 4 6
    mixed_representative_code094 mixed_gram_dimension004

theorem mixed_shape_code094 :
    directData.mixedMaps[94]!.representative < 5 ∧
      directData.mixedMaps[94]!.signs.size = directData.mixedMaps[94]!.pairNumbers.size ∧
      directData.mixedMaps[94]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 94).dimension := by
  apply mixed_shape_of_queries directData 94 4 6
    mixed_representative_code094 (by decide)
  · rw [mixed_signs_code094]
    decide
  · rw [mixed_numbers_code094]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
