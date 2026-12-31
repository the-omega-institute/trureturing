/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code146Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code146 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code146Facts.holo_dimension_code146
   digest: Exact holo_dimension_code146 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers146 : Array Nat := #[259, 996, 1140, 1093, 1045, 1457, 1715, 2008, 1914]
def holoSigns146 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code146 :
    (directData.holoMaps[146]!.representative,
      directData.holoMaps[146]!.pairNumbers,
      directData.holoMaps[146]!.signs) =
        (3,holoNumbers146,holoSigns146) := by
  exact projection_of_list_query directData.holoMaps 146
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers146,holoSigns146) (by decide +kernel)

theorem holo_representative_code146 : directData.holoMaps[146]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers146 holoSigns146 holo_map_data_code146

theorem holo_numbers_code146 : directData.holoMaps[146]!.pairNumbers = holoNumbers146 :=
  map_numbers_of_tuple _ 3 holoNumbers146 holoSigns146 holo_map_data_code146

theorem holo_signs_code146 : directData.holoMaps[146]!.signs = holoSigns146 :=
  map_signs_of_tuple _ 3 holoNumbers146 holoSigns146 holo_map_data_code146

theorem holo_dimension_code146 :
    ((holoCoordinates directData).gram 146).dimension = 9 :=
  holo_dimension_of_queries directData 146 3 9
    holo_representative_code146 holo_gram_dimension003

theorem holo_shape_code146 :
    directData.holoMaps[146]!.representative < 5 ∧
      directData.holoMaps[146]!.signs.size = directData.holoMaps[146]!.pairNumbers.size ∧
      directData.holoMaps[146]!.pairNumbers.size =
        ((holoCoordinates directData).gram 146).dimension := by
  apply holo_shape_of_queries directData 146 3 9
    holo_representative_code146 (by decide)
  · rw [holo_signs_code146]
    decide
  · rw [holo_numbers_code146]
    decide
  · exact holo_gram_dimension003

def mixedNumbers146 : Array Nat := #[265, 1132, 1330, 1264, 1198, 1808, 2276, 3838, 4036, 3970, 3904, 4291, 4388, 4448, 3394, 3658, 2734, 2998]
def mixedSigns146 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code146 :
    (directData.mixedMaps[146]!.representative,
      directData.mixedMaps[146]!.pairNumbers,
      directData.mixedMaps[146]!.signs) =
        (3,mixedNumbers146,mixedSigns146) := by
  exact projection_of_list_query directData.mixedMaps 146
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers146,mixedSigns146) (by decide +kernel)

theorem mixed_representative_code146 : directData.mixedMaps[146]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers146 mixedSigns146 mixed_map_data_code146

theorem mixed_numbers_code146 : directData.mixedMaps[146]!.pairNumbers = mixedNumbers146 :=
  map_numbers_of_tuple _ 3 mixedNumbers146 mixedSigns146 mixed_map_data_code146

theorem mixed_signs_code146 : directData.mixedMaps[146]!.signs = mixedSigns146 :=
  map_signs_of_tuple _ 3 mixedNumbers146 mixedSigns146 mixed_map_data_code146

theorem mixed_dimension_code146 :
    ((mixedCoordinates directData).gram 146).dimension = 18 :=
  mixed_dimension_of_queries directData 146 3 18
    mixed_representative_code146 mixed_gram_dimension003

theorem mixed_shape_code146 :
    directData.mixedMaps[146]!.representative < 5 ∧
      directData.mixedMaps[146]!.signs.size = directData.mixedMaps[146]!.pairNumbers.size ∧
      directData.mixedMaps[146]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 146).dimension := by
  apply mixed_shape_of_queries directData 146 3 18
    mixed_representative_code146 (by decide)
  · rw [mixed_signs_code146]
    decide
  · rw [mixed_numbers_code146]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
