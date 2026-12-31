/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code177Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code177 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/Code177Facts.holo_dimension_code177
   digest: Exact holo_dimension_code177 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers177 : Array Nat := #[251, 1595, 1697, 1664, 1630, 1445, 1138, 1926, 2061]
def holoSigns177 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code177 :
    (directData.holoMaps[177]!.representative,
      directData.holoMaps[177]!.pairNumbers,
      directData.holoMaps[177]!.signs) =
        (3,holoNumbers177,holoSigns177) := by
  exact projection_of_list_query directData.holoMaps 177
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers177,holoSigns177) (by decide +kernel)

theorem holo_representative_code177 : directData.holoMaps[177]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers177 holoSigns177 holo_map_data_code177

theorem holo_numbers_code177 : directData.holoMaps[177]!.pairNumbers = holoNumbers177 :=
  map_numbers_of_tuple _ 3 holoNumbers177 holoSigns177 holo_map_data_code177

theorem holo_signs_code177 : directData.holoMaps[177]!.signs = holoSigns177 :=
  map_signs_of_tuple _ 3 holoNumbers177 holoSigns177 holo_map_data_code177

theorem holo_dimension_code177 :
    ((holoCoordinates directData).gram 177).dimension = 9 :=
  holo_dimension_of_queries directData 177 3 9
    holo_representative_code177 holo_gram_dimension003

theorem holo_shape_code177 :
    directData.holoMaps[177]!.representative < 5 ∧
      directData.holoMaps[177]!.signs.size = directData.holoMaps[177]!.pairNumbers.size ∧
      directData.holoMaps[177]!.pairNumbers.size =
        ((holoCoordinates directData).gram 177).dimension := by
  apply holo_shape_of_queries directData 177 3 9
    holo_representative_code177 (by decide)
  · rw [holo_signs_code177]
    decide
  · rw [holo_numbers_code177]
    decide
  · exact holo_gram_dimension003

def mixedNumbers177 : Array Nat := #[257, 2060, 2258, 2192, 2126, 1796, 1328, 3182, 3380, 3314, 3248, 3755, 3704, 3644, 2746, 3142, 4066, 4462]
def mixedSigns177 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code177 :
    (directData.mixedMaps[177]!.representative,
      directData.mixedMaps[177]!.pairNumbers,
      directData.mixedMaps[177]!.signs) =
        (3,mixedNumbers177,mixedSigns177) := by
  exact projection_of_list_query directData.mixedMaps 177
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers177,mixedSigns177) (by decide +kernel)

theorem mixed_representative_code177 : directData.mixedMaps[177]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers177 mixedSigns177 mixed_map_data_code177

theorem mixed_numbers_code177 : directData.mixedMaps[177]!.pairNumbers = mixedNumbers177 :=
  map_numbers_of_tuple _ 3 mixedNumbers177 mixedSigns177 mixed_map_data_code177

theorem mixed_signs_code177 : directData.mixedMaps[177]!.signs = mixedSigns177 :=
  map_signs_of_tuple _ 3 mixedNumbers177 mixedSigns177 mixed_map_data_code177

theorem mixed_dimension_code177 :
    ((mixedCoordinates directData).gram 177).dimension = 18 :=
  mixed_dimension_of_queries directData 177 3 18
    mixed_representative_code177 mixed_gram_dimension003

theorem mixed_shape_code177 :
    directData.mixedMaps[177]!.representative < 5 ∧
      directData.mixedMaps[177]!.signs.size = directData.mixedMaps[177]!.pairNumbers.size ∧
      directData.mixedMaps[177]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 177).dimension := by
  apply mixed_shape_of_queries directData 177 3 18
    mixed_representative_code177 (by decide)
  · rw [mixed_signs_code177]
    decide
  · rw [mixed_numbers_code177]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
