/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code149Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code149 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/Code149Facts.holo_dimension_code149
   digest: Exact holo_dimension_code149 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers149 : Array Nat := #[246, 308, 488, 429, 369, 724, 937, 1921, 1946]
def holoSigns149 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code149 :
    (directData.holoMaps[149]!.representative,
      directData.holoMaps[149]!.pairNumbers,
      directData.holoMaps[149]!.signs) =
        (3,holoNumbers149,holoSigns149) := by
  exact projection_of_list_query directData.holoMaps 149
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers149,holoSigns149) (by decide +kernel)

theorem holo_representative_code149 : directData.holoMaps[149]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers149 holoSigns149 holo_map_data_code149

theorem holo_numbers_code149 : directData.holoMaps[149]!.pairNumbers = holoNumbers149 :=
  map_numbers_of_tuple _ 3 holoNumbers149 holoSigns149 holo_map_data_code149

theorem holo_signs_code149 : directData.holoMaps[149]!.signs = holoSigns149 :=
  map_signs_of_tuple _ 3 holoNumbers149 holoSigns149 holo_map_data_code149

theorem holo_dimension_code149 :
    ((holoCoordinates directData).gram 149).dimension = 9 :=
  holo_dimension_of_queries directData 149 3 9
    holo_representative_code149 holo_gram_dimension003

theorem holo_shape_code149 :
    directData.holoMaps[149]!.representative < 5 ∧
      directData.holoMaps[149]!.signs.size = directData.holoMaps[149]!.pairNumbers.size ∧
      directData.holoMaps[149]!.pairNumbers.size =
        ((holoCoordinates directData).gram 149).dimension := by
  apply holo_shape_of_queries directData 149 3 9
    holo_representative_code149 (by decide)
  · rw [holo_signs_code149]
    decide
  · rw [holo_numbers_code149]
    decide
  · exact holo_gram_dimension003

def mixedNumbers149 : Array Nat := #[252, 318, 516, 450, 384, 790, 1057, 3156, 3354, 3288, 3222, 3420, 3499, 3562, 2741, 2807, 4061, 4127]
def mixedSigns149 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code149 :
    (directData.mixedMaps[149]!.representative,
      directData.mixedMaps[149]!.pairNumbers,
      directData.mixedMaps[149]!.signs) =
        (3,mixedNumbers149,mixedSigns149) := by
  exact projection_of_list_query directData.mixedMaps 149
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers149,mixedSigns149) (by decide +kernel)

theorem mixed_representative_code149 : directData.mixedMaps[149]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers149 mixedSigns149 mixed_map_data_code149

theorem mixed_numbers_code149 : directData.mixedMaps[149]!.pairNumbers = mixedNumbers149 :=
  map_numbers_of_tuple _ 3 mixedNumbers149 mixedSigns149 mixed_map_data_code149

theorem mixed_signs_code149 : directData.mixedMaps[149]!.signs = mixedSigns149 :=
  map_signs_of_tuple _ 3 mixedNumbers149 mixedSigns149 mixed_map_data_code149

theorem mixed_dimension_code149 :
    ((mixedCoordinates directData).gram 149).dimension = 18 :=
  mixed_dimension_of_queries directData 149 3 18
    mixed_representative_code149 mixed_gram_dimension003

theorem mixed_shape_code149 :
    directData.mixedMaps[149]!.representative < 5 ∧
      directData.mixedMaps[149]!.signs.size = directData.mixedMaps[149]!.pairNumbers.size ∧
      directData.mixedMaps[149]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 149).dimension := by
  apply mixed_shape_of_queries directData 149 3 18
    mixed_representative_code149 (by decide)
  · rw [mixed_signs_code149]
    decide
  · rw [mixed_numbers_code149]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
