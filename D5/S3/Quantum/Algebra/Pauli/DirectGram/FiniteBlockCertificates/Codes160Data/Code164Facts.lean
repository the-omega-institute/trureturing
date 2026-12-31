/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code164Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code164 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code164Facts.holo_dimension_code164
   digest: Exact holo_dimension_code164 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers164 : Array Nat := #[229, 291, 471, 412, 352, 707, 920, 1156, 1110]
def holoSigns164 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code164 :
    (directData.holoMaps[164]!.representative,
      directData.holoMaps[164]!.pairNumbers,
      directData.holoMaps[164]!.signs) =
        (3,holoNumbers164,holoSigns164) := by
  exact projection_of_list_query directData.holoMaps 164
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers164,holoSigns164) (by decide +kernel)

theorem holo_representative_code164 : directData.holoMaps[164]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers164 holoSigns164 holo_map_data_code164

theorem holo_numbers_code164 : directData.holoMaps[164]!.pairNumbers = holoNumbers164 :=
  map_numbers_of_tuple _ 3 holoNumbers164 holoSigns164 holo_map_data_code164

theorem holo_signs_code164 : directData.holoMaps[164]!.signs = holoSigns164 :=
  map_signs_of_tuple _ 3 holoNumbers164 holoSigns164 holo_map_data_code164

theorem holo_dimension_code164 :
    ((holoCoordinates directData).gram 164).dimension = 9 :=
  holo_dimension_of_queries directData 164 3 9
    holo_representative_code164 holo_gram_dimension003

theorem holo_shape_code164 :
    directData.holoMaps[164]!.representative < 5 ∧
      directData.holoMaps[164]!.signs.size = directData.holoMaps[164]!.pairNumbers.size ∧
      directData.holoMaps[164]!.pairNumbers.size =
        ((holoCoordinates directData).gram 164).dimension := by
  apply holo_shape_of_queries directData 164 3 9
    holo_representative_code164 (by decide)
  · rw [holo_signs_code164]
    decide
  · rw [holo_numbers_code164]
    decide
  · exact holo_gram_dimension003

def mixedNumbers164 : Array Nat := #[235, 301, 499, 433, 367, 773, 1040, 2017, 2215, 2149, 2083, 2281, 2360, 2423, 1762, 1828, 1300, 1366]
def mixedSigns164 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code164 :
    (directData.mixedMaps[164]!.representative,
      directData.mixedMaps[164]!.pairNumbers,
      directData.mixedMaps[164]!.signs) =
        (3,mixedNumbers164,mixedSigns164) := by
  exact projection_of_list_query directData.mixedMaps 164
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers164,mixedSigns164) (by decide +kernel)

theorem mixed_representative_code164 : directData.mixedMaps[164]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers164 mixedSigns164 mixed_map_data_code164

theorem mixed_numbers_code164 : directData.mixedMaps[164]!.pairNumbers = mixedNumbers164 :=
  map_numbers_of_tuple _ 3 mixedNumbers164 mixedSigns164 mixed_map_data_code164

theorem mixed_signs_code164 : directData.mixedMaps[164]!.signs = mixedSigns164 :=
  map_signs_of_tuple _ 3 mixedNumbers164 mixedSigns164 mixed_map_data_code164

theorem mixed_dimension_code164 :
    ((mixedCoordinates directData).gram 164).dimension = 18 :=
  mixed_dimension_of_queries directData 164 3 18
    mixed_representative_code164 mixed_gram_dimension003

theorem mixed_shape_code164 :
    directData.mixedMaps[164]!.representative < 5 ∧
      directData.mixedMaps[164]!.signs.size = directData.mixedMaps[164]!.pairNumbers.size ∧
      directData.mixedMaps[164]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 164).dimension := by
  apply mixed_shape_of_queries directData 164 3 18
    mixed_representative_code164 (by decide)
  · rw [mixed_signs_code164]
    decide
  · rw [mixed_numbers_code164]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
