/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code115Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code115 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/Code115Facts.holo_dimension_code115
   digest: Exact holo_dimension_code115 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers115 : Array Nat := #[781, 1318, 1555, 1521, 1483, 1277, 1800, 2000, 2043]
def holoSigns115 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code115 :
    (directData.holoMaps[115]!.representative,
      directData.holoMaps[115]!.pairNumbers,
      directData.holoMaps[115]!.signs) =
        (3,holoNumbers115,holoSigns115) := by
  exact projection_of_list_query directData.holoMaps 115
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers115,holoSigns115) (by decide +kernel)

theorem holo_representative_code115 : directData.holoMaps[115]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers115 holoSigns115 holo_map_data_code115

theorem holo_numbers_code115 : directData.holoMaps[115]!.pairNumbers = holoNumbers115 :=
  map_numbers_of_tuple _ 3 holoNumbers115 holoSigns115 holo_map_data_code115

theorem holo_signs_code115 : directData.holoMaps[115]!.signs = holoSigns115 :=
  map_signs_of_tuple _ 3 holoNumbers115 holoSigns115 holo_map_data_code115

theorem holo_dimension_code115 :
    ((holoCoordinates directData).gram 115).dimension = 9 :=
  holo_dimension_of_queries directData 115 3 9
    holo_representative_code115 holo_gram_dimension003

theorem holo_shape_code115 :
    directData.holoMaps[115]!.representative < 5 ∧
      directData.holoMaps[115]!.signs.size = directData.holoMaps[115]!.pairNumbers.size ∧
      directData.holoMaps[115]!.pairNumbers.size =
        ((holoCoordinates directData).gram 115).dimension := by
  apply holo_shape_of_queries directData 115 3 9
    holo_representative_code115 (by decide)
  · rw [holo_signs_code115]
    decide
  · rw [holo_numbers_code115]
    decide
  · exact holo_gram_dimension003

def mixedNumbers115 : Array Nat := #[859, 1594, 1990, 1927, 1861, 1530, 2466, 3178, 3574, 3511, 3445, 3697, 3654, 3774, 2946, 3078, 4266, 4398]
def mixedSigns115 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code115 :
    (directData.mixedMaps[115]!.representative,
      directData.mixedMaps[115]!.pairNumbers,
      directData.mixedMaps[115]!.signs) =
        (3,mixedNumbers115,mixedSigns115) := by
  exact projection_of_list_query directData.mixedMaps 115
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers115,mixedSigns115) (by decide +kernel)

theorem mixed_representative_code115 : directData.mixedMaps[115]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers115 mixedSigns115 mixed_map_data_code115

theorem mixed_numbers_code115 : directData.mixedMaps[115]!.pairNumbers = mixedNumbers115 :=
  map_numbers_of_tuple _ 3 mixedNumbers115 mixedSigns115 mixed_map_data_code115

theorem mixed_signs_code115 : directData.mixedMaps[115]!.signs = mixedSigns115 :=
  map_signs_of_tuple _ 3 mixedNumbers115 mixedSigns115 mixed_map_data_code115

theorem mixed_dimension_code115 :
    ((mixedCoordinates directData).gram 115).dimension = 18 :=
  mixed_dimension_of_queries directData 115 3 18
    mixed_representative_code115 mixed_gram_dimension003

theorem mixed_shape_code115 :
    directData.mixedMaps[115]!.representative < 5 ∧
      directData.mixedMaps[115]!.signs.size = directData.mixedMaps[115]!.pairNumbers.size ∧
      directData.mixedMaps[115]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 115).dimension := by
  apply mixed_shape_of_queries directData 115 3 18
    mixed_representative_code115 (by decide)
  · rw [mixed_signs_code115]
    decide
  · rw [mixed_numbers_code115]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
