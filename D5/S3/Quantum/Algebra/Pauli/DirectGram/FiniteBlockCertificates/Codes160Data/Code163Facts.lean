/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code163Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code163 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code163Facts.holo_dimension_code163
   digest: Exact holo_dimension_code163 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers163 : Array Nat := #[240, 1305, 1428, 1388, 1347, 1129, 1694, 2140, 2205]
def holoSigns163 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code163 :
    (directData.holoMaps[163]!.representative,
      directData.holoMaps[163]!.pairNumbers,
      directData.holoMaps[163]!.signs) =
        (3,holoNumbers163,holoSigns163) := by
  exact projection_of_list_query directData.holoMaps 163
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers163,holoSigns163) (by decide +kernel)

theorem holo_representative_code163 : directData.holoMaps[163]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers163 holoSigns163 holo_map_data_code163

theorem holo_numbers_code163 : directData.holoMaps[163]!.pairNumbers = holoNumbers163 :=
  map_numbers_of_tuple _ 3 holoNumbers163 holoSigns163 holo_map_data_code163

theorem holo_signs_code163 : directData.holoMaps[163]!.signs = holoSigns163 :=
  map_signs_of_tuple _ 3 holoNumbers163 holoSigns163 holo_map_data_code163

theorem holo_dimension_code163 :
    ((holoCoordinates directData).gram 163).dimension = 9 :=
  holo_dimension_of_queries directData 163 3 9
    holo_representative_code163 holo_gram_dimension003

theorem holo_shape_code163 :
    directData.holoMaps[163]!.representative < 5 ∧
      directData.holoMaps[163]!.signs.size = directData.holoMaps[163]!.pairNumbers.size ∧
      directData.holoMaps[163]!.pairNumbers.size =
        ((holoCoordinates directData).gram 163).dimension := by
  apply holo_shape_of_queries directData 163 3 9
    holo_representative_code163 (by decide)
  · rw [holo_signs_code163]
    decide
  · rw [holo_numbers_code163]
    decide
  · exact holo_gram_dimension003

def mixedNumbers163 : Array Nat := #[246, 1581, 1779, 1713, 1647, 1319, 2255, 2505, 2703, 2637, 2571, 3018, 2981, 3101, 3415, 3745, 4075, 4405]
def mixedSigns163 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code163 :
    (directData.mixedMaps[163]!.representative,
      directData.mixedMaps[163]!.pairNumbers,
      directData.mixedMaps[163]!.signs) =
        (3,mixedNumbers163,mixedSigns163) := by
  exact projection_of_list_query directData.mixedMaps 163
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers163,mixedSigns163) (by decide +kernel)

theorem mixed_representative_code163 : directData.mixedMaps[163]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers163 mixedSigns163 mixed_map_data_code163

theorem mixed_numbers_code163 : directData.mixedMaps[163]!.pairNumbers = mixedNumbers163 :=
  map_numbers_of_tuple _ 3 mixedNumbers163 mixedSigns163 mixed_map_data_code163

theorem mixed_signs_code163 : directData.mixedMaps[163]!.signs = mixedSigns163 :=
  map_signs_of_tuple _ 3 mixedNumbers163 mixedSigns163 mixed_map_data_code163

theorem mixed_dimension_code163 :
    ((mixedCoordinates directData).gram 163).dimension = 18 :=
  mixed_dimension_of_queries directData 163 3 18
    mixed_representative_code163 mixed_gram_dimension003

theorem mixed_shape_code163 :
    directData.mixedMaps[163]!.representative < 5 ∧
      directData.mixedMaps[163]!.signs.size = directData.mixedMaps[163]!.pairNumbers.size ∧
      directData.mixedMaps[163]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 163).dimension := by
  apply mixed_shape_of_queries directData 163 3 18
    mixed_representative_code163 (by decide)
  · rw [mixed_signs_code163]
    decide
  · rw [mixed_numbers_code163]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
