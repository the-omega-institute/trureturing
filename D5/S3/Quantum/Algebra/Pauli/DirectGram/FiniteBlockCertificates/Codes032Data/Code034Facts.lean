/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code034Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code034 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code034Facts.holo_dimension_code034
   digest: Exact holo_dimension_code034 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers034 : Array Nat := #[23, 90, 156, 221, 285, 528, 755, 1821, 2076, 2231, 966, 1017, 1067, 1116, 1164, 1211, 1257, 2004, 2189, 2274]
def holoSigns034 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code034 :
    (directData.holoMaps[34]!.representative,
      directData.holoMaps[34]!.pairNumbers,
      directData.holoMaps[34]!.signs) =
        (1,holoNumbers034,holoSigns034) := by
  exact projection_of_list_query directData.holoMaps 34
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers034,holoSigns034) (by decide +kernel)

theorem holo_representative_code034 : directData.holoMaps[34]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers034 holoSigns034 holo_map_data_code034

theorem holo_numbers_code034 : directData.holoMaps[34]!.pairNumbers = holoNumbers034 :=
  map_numbers_of_tuple _ 1 holoNumbers034 holoSigns034 holo_map_data_code034

theorem holo_signs_code034 : directData.holoMaps[34]!.signs = holoSigns034 :=
  map_signs_of_tuple _ 1 holoNumbers034 holoSigns034 holo_map_data_code034

theorem holo_dimension_code034 :
    ((holoCoordinates directData).gram 34).dimension = 20 :=
  holo_dimension_of_queries directData 34 1 20
    holo_representative_code034 holo_gram_dimension001

theorem holo_shape_code034 :
    directData.holoMaps[34]!.representative < 5 ∧
      directData.holoMaps[34]!.signs.size = directData.holoMaps[34]!.pairNumbers.size ∧
      directData.holoMaps[34]!.pairNumbers.size =
        ((holoCoordinates directData).gram 34).dimension := by
  apply holo_shape_of_queries directData 34 1 20
    holo_representative_code034 (by decide)
  · rw [holo_signs_code034]
    decide
  · rw [holo_numbers_code034]
    decide
  · exact holo_gram_dimension001

def mixedNumbers034 : Array Nat := #[23, 91, 159, 227, 295, 564, 833, 2524, 3204, 3884, 1541, 1609, 1677, 1745, 1813, 1884, 1955, 3052, 3732, 4412, 1102, 1170, 1238, 1306, 1374, 1442, 1510, 2994, 3674, 4354, 2026, 2094, 2162, 2230, 2298, 2366, 2434, 3126, 3806, 4486]
def mixedSigns034 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code034 :
    (directData.mixedMaps[34]!.representative,
      directData.mixedMaps[34]!.pairNumbers,
      directData.mixedMaps[34]!.signs) =
        (1,mixedNumbers034,mixedSigns034) := by
  exact projection_of_list_query directData.mixedMaps 34
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers034,mixedSigns034) (by decide +kernel)

theorem mixed_representative_code034 : directData.mixedMaps[34]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers034 mixedSigns034 mixed_map_data_code034

theorem mixed_numbers_code034 : directData.mixedMaps[34]!.pairNumbers = mixedNumbers034 :=
  map_numbers_of_tuple _ 1 mixedNumbers034 mixedSigns034 mixed_map_data_code034

theorem mixed_signs_code034 : directData.mixedMaps[34]!.signs = mixedSigns034 :=
  map_signs_of_tuple _ 1 mixedNumbers034 mixedSigns034 mixed_map_data_code034

theorem mixed_dimension_code034 :
    ((mixedCoordinates directData).gram 34).dimension = 40 :=
  mixed_dimension_of_queries directData 34 1 40
    mixed_representative_code034 mixed_gram_dimension001

theorem mixed_shape_code034 :
    directData.mixedMaps[34]!.representative < 5 ∧
      directData.mixedMaps[34]!.signs.size = directData.mixedMaps[34]!.pairNumbers.size ∧
      directData.mixedMaps[34]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 34).dimension := by
  apply mixed_shape_of_queries directData 34 1 40
    mixed_representative_code034 (by decide)
  · rw [mixed_signs_code034]
    decide
  · rw [mixed_numbers_code034]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
