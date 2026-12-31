/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code018Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code018 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes016Data/Code018Facts.holo_dimension_code018
   digest: Exact holo_dimension_code018 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers018 : Array Nat := #[64, 993, 1044, 1094, 1143, 1191, 1238, 1284, 1331, 1610, 2005, 1830, 2056, 2036]
def holoSigns018 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code018 :
    (directData.holoMaps[18]!.representative,
      directData.holoMaps[18]!.pairNumbers,
      directData.holoMaps[18]!.signs) =
        (2,holoNumbers018,holoSigns018) := by
  exact projection_of_list_query directData.holoMaps 18
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers018,holoSigns018) (by decide +kernel)

theorem holo_representative_code018 : directData.holoMaps[18]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers018 holoSigns018 holo_map_data_code018

theorem holo_numbers_code018 : directData.holoMaps[18]!.pairNumbers = holoNumbers018 :=
  map_numbers_of_tuple _ 2 holoNumbers018 holoSigns018 holo_map_data_code018

theorem holo_signs_code018 : directData.holoMaps[18]!.signs = holoSigns018 :=
  map_signs_of_tuple _ 2 holoNumbers018 holoSigns018 holo_map_data_code018

theorem holo_dimension_code018 :
    ((holoCoordinates directData).gram 18).dimension = 14 :=
  holo_dimension_of_queries directData 18 2 14
    holo_representative_code018 holo_gram_dimension002

theorem holo_shape_code018 :
    directData.holoMaps[18]!.representative < 5 ∧
      directData.holoMaps[18]!.signs.size = directData.holoMaps[18]!.pairNumbers.size ∧
      directData.holoMaps[18]!.pairNumbers.size =
        ((holoCoordinates directData).gram 18).dimension := by
  apply holo_shape_of_queries directData 18 2 14
    holo_representative_code018 (by decide)
  · rw [holo_signs_code018]
    decide
  · rw [holo_numbers_code018]
    decide
  · exact holo_gram_dimension002

def mixedNumbers018 : Array Nat := #[64, 1129, 1197, 1265, 1333, 1401, 1469, 1537, 1607, 2075, 3835, 3903, 3971, 4039, 4107, 4175, 4243, 4288, 4385, 4445, 3193, 3655, 3731, 3797, 2533, 2995, 3071, 3137]
def mixedSigns018 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code018 :
    (directData.mixedMaps[18]!.representative,
      directData.mixedMaps[18]!.pairNumbers,
      directData.mixedMaps[18]!.signs) =
        (2,mixedNumbers018,mixedSigns018) := by
  exact projection_of_list_query directData.mixedMaps 18
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers018,mixedSigns018) (by decide +kernel)

theorem mixed_representative_code018 : directData.mixedMaps[18]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers018 mixedSigns018 mixed_map_data_code018

theorem mixed_numbers_code018 : directData.mixedMaps[18]!.pairNumbers = mixedNumbers018 :=
  map_numbers_of_tuple _ 2 mixedNumbers018 mixedSigns018 mixed_map_data_code018

theorem mixed_signs_code018 : directData.mixedMaps[18]!.signs = mixedSigns018 :=
  map_signs_of_tuple _ 2 mixedNumbers018 mixedSigns018 mixed_map_data_code018

theorem mixed_dimension_code018 :
    ((mixedCoordinates directData).gram 18).dimension = 28 :=
  mixed_dimension_of_queries directData 18 2 28
    mixed_representative_code018 mixed_gram_dimension002

theorem mixed_shape_code018 :
    directData.mixedMaps[18]!.representative < 5 ∧
      directData.mixedMaps[18]!.signs.size = directData.mixedMaps[18]!.pairNumbers.size ∧
      directData.mixedMaps[18]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 18).dimension := by
  apply mixed_shape_of_queries directData 18 2 28
    mixed_representative_code018 (by decide)
  · rw [mixed_signs_code018]
    decide
  · rw [mixed_numbers_code018]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes016Data
