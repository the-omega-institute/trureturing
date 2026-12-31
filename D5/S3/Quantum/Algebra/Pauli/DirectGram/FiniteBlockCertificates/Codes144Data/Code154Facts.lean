/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code154Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code154 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code154Facts.holo_dimension_code154
   digest: Exact holo_dimension_code154 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers154 : Array Nat := #[195, 995, 1092, 1046, 1141, 1416, 1681, 2007, 1887]
def holoSigns154 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code154 :
    (directData.holoMaps[154]!.representative,
      directData.holoMaps[154]!.pairNumbers,
      directData.holoMaps[154]!.signs) =
        (3,holoNumbers154,holoSigns154) := by
  exact projection_of_list_query directData.holoMaps 154
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers154,holoSigns154) (by decide +kernel)

theorem holo_representative_code154 : directData.holoMaps[154]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers154 holoSigns154 holo_map_data_code154

theorem holo_numbers_code154 : directData.holoMaps[154]!.pairNumbers = holoNumbers154 :=
  map_numbers_of_tuple _ 3 holoNumbers154 holoSigns154 holo_map_data_code154

theorem holo_signs_code154 : directData.holoMaps[154]!.signs = holoSigns154 :=
  map_signs_of_tuple _ 3 holoNumbers154 holoSigns154 holo_map_data_code154

theorem holo_dimension_code154 :
    ((holoCoordinates directData).gram 154).dimension = 9 :=
  holo_dimension_of_queries directData 154 3 9
    holo_representative_code154 holo_gram_dimension003

theorem holo_shape_code154 :
    directData.holoMaps[154]!.representative < 5 ∧
      directData.holoMaps[154]!.signs.size = directData.holoMaps[154]!.pairNumbers.size ∧
      directData.holoMaps[154]!.pairNumbers.size =
        ((holoCoordinates directData).gram 154).dimension := by
  apply holo_shape_of_queries directData 154 3 9
    holo_representative_code154 (by decide)
  · rw [holo_signs_code154]
    decide
  · rw [holo_numbers_code154]
    decide
  · exact holo_gram_dimension003

def mixedNumbers154 : Array Nat := #[198, 1131, 1263, 1199, 1331, 1741, 2209, 3837, 3969, 3905, 4037, 4290, 4387, 4447, 3327, 3657, 2667, 2997]
def mixedSigns154 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code154 :
    (directData.mixedMaps[154]!.representative,
      directData.mixedMaps[154]!.pairNumbers,
      directData.mixedMaps[154]!.signs) =
        (3,mixedNumbers154,mixedSigns154) := by
  exact projection_of_list_query directData.mixedMaps 154
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers154,mixedSigns154) (by decide +kernel)

theorem mixed_representative_code154 : directData.mixedMaps[154]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers154 mixedSigns154 mixed_map_data_code154

theorem mixed_numbers_code154 : directData.mixedMaps[154]!.pairNumbers = mixedNumbers154 :=
  map_numbers_of_tuple _ 3 mixedNumbers154 mixedSigns154 mixed_map_data_code154

theorem mixed_signs_code154 : directData.mixedMaps[154]!.signs = mixedSigns154 :=
  map_signs_of_tuple _ 3 mixedNumbers154 mixedSigns154 mixed_map_data_code154

theorem mixed_dimension_code154 :
    ((mixedCoordinates directData).gram 154).dimension = 18 :=
  mixed_dimension_of_queries directData 154 3 18
    mixed_representative_code154 mixed_gram_dimension003

theorem mixed_shape_code154 :
    directData.mixedMaps[154]!.representative < 5 ∧
      directData.mixedMaps[154]!.signs.size = directData.mixedMaps[154]!.pairNumbers.size ∧
      directData.mixedMaps[154]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 154).dimension := by
  apply mixed_shape_of_queries directData 154 3 18
    mixed_representative_code154 (by decide)
  · rw [mixed_signs_code154]
    decide
  · rw [mixed_numbers_code154]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
