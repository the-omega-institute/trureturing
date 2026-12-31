/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code054Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code054 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes048Data/Code054Facts.holo_dimension_code054
   digest: Exact holo_dimension_code054 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers054 : Array Nat := #[323, 1326, 1488, 1533, 1570, 1196, 1747, 2031, 1941]
def holoSigns054 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code054 :
    (directData.holoMaps[54]!.representative,
      directData.holoMaps[54]!.pairNumbers,
      directData.holoMaps[54]!.signs) =
        (3,holoNumbers054,holoSigns054) := by
  exact projection_of_list_query directData.holoMaps 54
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers054,holoSigns054) (by decide +kernel)

theorem holo_representative_code054 : directData.holoMaps[54]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers054 holoSigns054 holo_map_data_code054

theorem holo_numbers_code054 : directData.holoMaps[54]!.pairNumbers = holoNumbers054 :=
  map_numbers_of_tuple _ 3 holoNumbers054 holoSigns054 holo_map_data_code054

theorem holo_signs_code054 : directData.holoMaps[54]!.signs = holoSigns054 :=
  map_signs_of_tuple _ 3 holoNumbers054 holoSigns054 holo_map_data_code054

theorem holo_dimension_code054 :
    ((holoCoordinates directData).gram 54).dimension = 9 :=
  holo_dimension_of_queries directData 54 3 9
    holo_representative_code054 holo_gram_dimension003

theorem holo_shape_code054 :
    directData.holoMaps[54]!.representative < 5 ∧
      directData.holoMaps[54]!.signs.size = directData.holoMaps[54]!.pairNumbers.size ∧
      directData.holoMaps[54]!.pairNumbers.size =
        ((holoCoordinates directData).gram 54).dimension := by
  apply holo_shape_of_queries directData 54 3 9
    holo_representative_code054 (by decide)
  · rw [holo_signs_code054]
    decide
  · rw [holo_numbers_code054]
    decide
  · exact holo_gram_dimension003

def mixedNumbers054 : Array Nat := #[333, 1602, 1866, 1939, 2005, 1406, 2342, 3846, 4110, 4183, 4249, 4359, 4322, 4442, 3462, 3726, 2802, 3066]
def mixedSigns054 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code054 :
    (directData.mixedMaps[54]!.representative,
      directData.mixedMaps[54]!.pairNumbers,
      directData.mixedMaps[54]!.signs) =
        (3,mixedNumbers054,mixedSigns054) := by
  exact projection_of_list_query directData.mixedMaps 54
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers054,mixedSigns054) (by decide +kernel)

theorem mixed_representative_code054 : directData.mixedMaps[54]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers054 mixedSigns054 mixed_map_data_code054

theorem mixed_numbers_code054 : directData.mixedMaps[54]!.pairNumbers = mixedNumbers054 :=
  map_numbers_of_tuple _ 3 mixedNumbers054 mixedSigns054 mixed_map_data_code054

theorem mixed_signs_code054 : directData.mixedMaps[54]!.signs = mixedSigns054 :=
  map_signs_of_tuple _ 3 mixedNumbers054 mixedSigns054 mixed_map_data_code054

theorem mixed_dimension_code054 :
    ((mixedCoordinates directData).gram 54).dimension = 18 :=
  mixed_dimension_of_queries directData 54 3 18
    mixed_representative_code054 mixed_gram_dimension003

theorem mixed_shape_code054 :
    directData.mixedMaps[54]!.representative < 5 ∧
      directData.mixedMaps[54]!.signs.size = directData.mixedMaps[54]!.pairNumbers.size ∧
      directData.mixedMaps[54]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 54).dimension := by
  apply mixed_shape_of_queries directData 54 3 18
    mixed_representative_code054 (by decide)
  · rw [mixed_signs_code054]
    decide
  · rw [mixed_numbers_code054]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes048Data
