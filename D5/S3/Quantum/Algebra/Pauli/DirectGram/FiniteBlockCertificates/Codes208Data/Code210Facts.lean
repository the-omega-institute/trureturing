/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code210Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code210 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code210Facts.holo_dimension_code210
   digest: Exact holo_dimension_code210 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers210 : Array Nat := #[949, 1146, 1281]
def holoSigns210 : Array Int := #[1, 1, 1]

theorem holo_map_data_code210 :
    (directData.holoMaps[210]!.representative,
      directData.holoMaps[210]!.pairNumbers,
      directData.holoMaps[210]!.signs) =
        (4,holoNumbers210,holoSigns210) := by
  exact projection_of_list_query directData.holoMaps 210
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers210,holoSigns210) (by decide +kernel)

theorem holo_representative_code210 : directData.holoMaps[210]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers210 holoSigns210 holo_map_data_code210

theorem holo_numbers_code210 : directData.holoMaps[210]!.pairNumbers = holoNumbers210 :=
  map_numbers_of_tuple _ 4 holoNumbers210 holoSigns210 holo_map_data_code210

theorem holo_signs_code210 : directData.holoMaps[210]!.signs = holoSigns210 :=
  map_signs_of_tuple _ 4 holoNumbers210 holoSigns210 holo_map_data_code210

theorem holo_dimension_code210 :
    ((holoCoordinates directData).gram 210).dimension = 3 :=
  holo_dimension_of_queries directData 210 4 3
    holo_representative_code210 holo_gram_dimension004

theorem holo_shape_code210 :
    directData.holoMaps[210]!.representative < 5 ∧
      directData.holoMaps[210]!.signs.size = directData.holoMaps[210]!.pairNumbers.size ∧
      directData.holoMaps[210]!.pairNumbers.size =
        ((holoCoordinates directData).gram 210).dimension := by
  apply holo_shape_of_queries directData 210 4 3
    holo_representative_code210 (by decide)
  · rw [holo_signs_code210]
    decide
  · rw [holo_numbers_code210]
    decide
  · exact holo_gram_dimension004

def mixedNumbers210 : Array Nat := #[1069, 1336, 1534, 4042, 4240, 4303]
def mixedSigns210 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code210 :
    (directData.mixedMaps[210]!.representative,
      directData.mixedMaps[210]!.pairNumbers,
      directData.mixedMaps[210]!.signs) =
        (4,mixedNumbers210,mixedSigns210) := by
  exact projection_of_list_query directData.mixedMaps 210
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers210,mixedSigns210) (by decide +kernel)

theorem mixed_representative_code210 : directData.mixedMaps[210]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers210 mixedSigns210 mixed_map_data_code210

theorem mixed_numbers_code210 : directData.mixedMaps[210]!.pairNumbers = mixedNumbers210 :=
  map_numbers_of_tuple _ 4 mixedNumbers210 mixedSigns210 mixed_map_data_code210

theorem mixed_signs_code210 : directData.mixedMaps[210]!.signs = mixedSigns210 :=
  map_signs_of_tuple _ 4 mixedNumbers210 mixedSigns210 mixed_map_data_code210

theorem mixed_dimension_code210 :
    ((mixedCoordinates directData).gram 210).dimension = 6 :=
  mixed_dimension_of_queries directData 210 4 6
    mixed_representative_code210 mixed_gram_dimension004

theorem mixed_shape_code210 :
    directData.mixedMaps[210]!.representative < 5 ∧
      directData.mixedMaps[210]!.signs.size = directData.mixedMaps[210]!.pairNumbers.size ∧
      directData.mixedMaps[210]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 210).dimension := by
  apply mixed_shape_of_queries directData 210 4 6
    mixed_representative_code210 (by decide)
  · rw [mixed_signs_code210]
    decide
  · rw [mixed_numbers_code210]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
