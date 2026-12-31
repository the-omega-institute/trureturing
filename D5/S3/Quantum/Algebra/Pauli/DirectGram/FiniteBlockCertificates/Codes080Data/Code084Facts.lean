/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code084Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code084 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code084Facts.holo_dimension_code084
   digest: Exact holo_dimension_code084 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers084 : Array Nat := #[62, 557, 616, 674, 731, 1240, 1535, 1781, 321, 787, 1958, 1828, 1986, 1939]
def holoSigns084 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code084 :
    (directData.holoMaps[84]!.representative,
      directData.holoMaps[84]!.pairNumbers,
      directData.holoMaps[84]!.signs) =
        (2,holoNumbers084,holoSigns084) := by
  exact projection_of_list_query directData.holoMaps 84
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers084,holoSigns084) (by decide +kernel)

theorem holo_representative_code084 : directData.holoMaps[84]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers084 holoSigns084 holo_map_data_code084

theorem holo_numbers_code084 : directData.holoMaps[84]!.pairNumbers = holoNumbers084 :=
  map_numbers_of_tuple _ 2 holoNumbers084 holoSigns084 holo_map_data_code084

theorem holo_signs_code084 : directData.holoMaps[84]!.signs = holoSigns084 :=
  map_signs_of_tuple _ 2 holoNumbers084 holoSigns084 holo_map_data_code084

theorem holo_dimension_code084 :
    ((holoCoordinates directData).gram 84).dimension = 14 :=
  holo_dimension_of_queries directData 84 2 14
    holo_representative_code084 holo_gram_dimension002

theorem holo_shape_code084 :
    directData.holoMaps[84]!.representative < 5 ∧
      directData.holoMaps[84]!.signs.size = directData.holoMaps[84]!.pairNumbers.size ∧
      directData.holoMaps[84]!.pairNumbers.size =
        ((holoCoordinates directData).gram 84).dimension := by
  apply holo_shape_of_queries directData 84 2 14
    holo_representative_code084 (by decide)
  · rw [holo_signs_code084]
    decide
  · rw [holo_numbers_code084]
    decide
  · exact holo_gram_dimension002

def mixedNumbers084 : Array Nat := #[62, 593, 661, 729, 797, 1471, 1941, 2411, 331, 865, 3827, 3895, 3963, 4031, 4309, 4383, 4457, 4154, 4099, 4225, 3191, 3521, 3460, 3592, 2531, 2861, 2800, 2932]
def mixedSigns084 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code084 :
    (directData.mixedMaps[84]!.representative,
      directData.mixedMaps[84]!.pairNumbers,
      directData.mixedMaps[84]!.signs) =
        (2,mixedNumbers084,mixedSigns084) := by
  exact projection_of_list_query directData.mixedMaps 84
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers084,mixedSigns084) (by decide +kernel)

theorem mixed_representative_code084 : directData.mixedMaps[84]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers084 mixedSigns084 mixed_map_data_code084

theorem mixed_numbers_code084 : directData.mixedMaps[84]!.pairNumbers = mixedNumbers084 :=
  map_numbers_of_tuple _ 2 mixedNumbers084 mixedSigns084 mixed_map_data_code084

theorem mixed_signs_code084 : directData.mixedMaps[84]!.signs = mixedSigns084 :=
  map_signs_of_tuple _ 2 mixedNumbers084 mixedSigns084 mixed_map_data_code084

theorem mixed_dimension_code084 :
    ((mixedCoordinates directData).gram 84).dimension = 28 :=
  mixed_dimension_of_queries directData 84 2 28
    mixed_representative_code084 mixed_gram_dimension002

theorem mixed_shape_code084 :
    directData.mixedMaps[84]!.representative < 5 ∧
      directData.mixedMaps[84]!.signs.size = directData.mixedMaps[84]!.pairNumbers.size ∧
      directData.mixedMaps[84]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 84).dimension := by
  apply mixed_shape_of_queries directData 84 2 28
    mixed_representative_code084 (by decide)
  · rw [mixed_signs_code084]
    decide
  · rw [mixed_numbers_code084]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
