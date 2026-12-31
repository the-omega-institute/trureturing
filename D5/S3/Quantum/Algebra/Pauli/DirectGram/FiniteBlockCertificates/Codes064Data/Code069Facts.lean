/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code069Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code069 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code069Facts.holo_dimension_code069
   digest: Exact holo_dimension_code069 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers069 : Array Nat := #[42, 537, 596, 654, 711, 1220, 1515, 1761, 301, 767, 2083, 2163, 2154, 2181]
def holoSigns069 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code069 :
    (directData.holoMaps[69]!.representative,
      directData.holoMaps[69]!.pairNumbers,
      directData.holoMaps[69]!.signs) =
        (2,holoNumbers069,holoSigns069) := by
  exact projection_of_list_query directData.holoMaps 69
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers069,holoSigns069) (by decide +kernel)

theorem holo_representative_code069 : directData.holoMaps[69]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers069 holoSigns069 holo_map_data_code069

theorem holo_numbers_code069 : directData.holoMaps[69]!.pairNumbers = holoNumbers069 :=
  map_numbers_of_tuple _ 2 holoNumbers069 holoSigns069 holo_map_data_code069

theorem holo_signs_code069 : directData.holoMaps[69]!.signs = holoSigns069 :=
  map_signs_of_tuple _ 2 holoNumbers069 holoSigns069 holo_map_data_code069

theorem holo_dimension_code069 :
    ((holoCoordinates directData).gram 69).dimension = 14 :=
  holo_dimension_of_queries directData 69 2 14
    holo_representative_code069 holo_gram_dimension002

theorem holo_shape_code069 :
    directData.holoMaps[69]!.representative < 5 ∧
      directData.holoMaps[69]!.signs.size = directData.holoMaps[69]!.pairNumbers.size ∧
      directData.holoMaps[69]!.pairNumbers.size =
        ((holoCoordinates directData).gram 69).dimension := by
  apply holo_shape_of_queries directData 69 2 14
    holo_representative_code069 (by decide)
  · rw [holo_signs_code069]
    decide
  · rw [holo_numbers_code069]
    decide
  · exact holo_gram_dimension002

def mixedNumbers069 : Array Nat := #[42, 573, 641, 709, 777, 1451, 1921, 2391, 311, 845, 2487, 2555, 2623, 2691, 2969, 3043, 3117, 2814, 2759, 2885, 3211, 3541, 3480, 3612, 3871, 4201, 4140, 4272]
def mixedSigns069 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code069 :
    (directData.mixedMaps[69]!.representative,
      directData.mixedMaps[69]!.pairNumbers,
      directData.mixedMaps[69]!.signs) =
        (2,mixedNumbers069,mixedSigns069) := by
  exact projection_of_list_query directData.mixedMaps 69
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers069,mixedSigns069) (by decide +kernel)

theorem mixed_representative_code069 : directData.mixedMaps[69]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers069 mixedSigns069 mixed_map_data_code069

theorem mixed_numbers_code069 : directData.mixedMaps[69]!.pairNumbers = mixedNumbers069 :=
  map_numbers_of_tuple _ 2 mixedNumbers069 mixedSigns069 mixed_map_data_code069

theorem mixed_signs_code069 : directData.mixedMaps[69]!.signs = mixedSigns069 :=
  map_signs_of_tuple _ 2 mixedNumbers069 mixedSigns069 mixed_map_data_code069

theorem mixed_dimension_code069 :
    ((mixedCoordinates directData).gram 69).dimension = 28 :=
  mixed_dimension_of_queries directData 69 2 28
    mixed_representative_code069 mixed_gram_dimension002

theorem mixed_shape_code069 :
    directData.mixedMaps[69]!.representative < 5 ∧
      directData.mixedMaps[69]!.signs.size = directData.mixedMaps[69]!.pairNumbers.size ∧
      directData.mixedMaps[69]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 69).dimension := by
  apply mixed_shape_of_queries directData 69 2 28
    mixed_representative_code069 (by decide)
  · rw [mixed_signs_code069]
    decide
  · rw [mixed_numbers_code069]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
