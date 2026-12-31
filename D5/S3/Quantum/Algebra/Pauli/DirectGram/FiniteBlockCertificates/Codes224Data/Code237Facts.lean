/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code237Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code237 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224Data/Code237Facts.holo_dimension_code237
   digest: Exact holo_dimension_code237 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers237 : Array Nat := #[661, 1658, 1754]
def holoSigns237 : Array Int := #[1, 1, 1]

theorem holo_map_data_code237 :
    (directData.holoMaps[237]!.representative,
      directData.holoMaps[237]!.pairNumbers,
      directData.holoMaps[237]!.signs) =
        (4,holoNumbers237,holoSigns237) := by
  exact projection_of_list_query directData.holoMaps 237
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers237,holoSigns237) (by decide +kernel)

theorem holo_representative_code237 : directData.holoMaps[237]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers237 holoSigns237 holo_map_data_code237

theorem holo_numbers_code237 : directData.holoMaps[237]!.pairNumbers = holoNumbers237 :=
  map_numbers_of_tuple _ 4 holoNumbers237 holoSigns237 holo_map_data_code237

theorem holo_signs_code237 : directData.holoMaps[237]!.signs = holoSigns237 :=
  map_signs_of_tuple _ 4 holoNumbers237 holoSigns237 holo_map_data_code237

theorem holo_dimension_code237 :
    ((holoCoordinates directData).gram 237).dimension = 3 :=
  holo_dimension_of_queries directData 237 4 3
    holo_representative_code237 holo_gram_dimension004

theorem holo_shape_code237 :
    directData.holoMaps[237]!.representative < 5 ∧
      directData.holoMaps[237]!.signs.size = directData.holoMaps[237]!.pairNumbers.size ∧
      directData.holoMaps[237]!.pairNumbers.size =
        ((holoCoordinates directData).gram 237).dimension := by
  apply holo_shape_of_queries directData 237 4 3
    holo_representative_code237 (by decide)
  · rw [holo_signs_code237]
    decide
  · rw [holo_numbers_code237]
    decide
  · exact holo_gram_dimension004

def mixedNumbers237 : Array Nat := #[716, 2186, 2384, 2648, 2846, 3092]
def mixedSigns237 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code237 :
    (directData.mixedMaps[237]!.representative,
      directData.mixedMaps[237]!.pairNumbers,
      directData.mixedMaps[237]!.signs) =
        (4,mixedNumbers237,mixedSigns237) := by
  exact projection_of_list_query directData.mixedMaps 237
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers237,mixedSigns237) (by decide +kernel)

theorem mixed_representative_code237 : directData.mixedMaps[237]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers237 mixedSigns237 mixed_map_data_code237

theorem mixed_numbers_code237 : directData.mixedMaps[237]!.pairNumbers = mixedNumbers237 :=
  map_numbers_of_tuple _ 4 mixedNumbers237 mixedSigns237 mixed_map_data_code237

theorem mixed_signs_code237 : directData.mixedMaps[237]!.signs = mixedSigns237 :=
  map_signs_of_tuple _ 4 mixedNumbers237 mixedSigns237 mixed_map_data_code237

theorem mixed_dimension_code237 :
    ((mixedCoordinates directData).gram 237).dimension = 6 :=
  mixed_dimension_of_queries directData 237 4 6
    mixed_representative_code237 mixed_gram_dimension004

theorem mixed_shape_code237 :
    directData.mixedMaps[237]!.representative < 5 ∧
      directData.mixedMaps[237]!.signs.size = directData.mixedMaps[237]!.pairNumbers.size ∧
      directData.mixedMaps[237]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 237).dimension := by
  apply mixed_shape_of_queries directData 237 4 6
    mixed_representative_code237 (by decide)
  · rw [mixed_signs_code237]
    decide
  · rw [mixed_numbers_code237]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes224Data
