/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code080Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code080 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code080Facts.holo_dimension_code080
   digest: Exact holo_dimension_code080 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers080 : Array Nat := #[63, 783, 838, 892, 945, 1285, 1573, 1812, 561, 320, 1982, 1829, 1938, 1962]
def holoSigns080 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code080 :
    (directData.holoMaps[80]!.representative,
      directData.holoMaps[80]!.pairNumbers,
      directData.holoMaps[80]!.signs) =
        (2,holoNumbers080,holoSigns080) := by
  exact projection_of_list_query directData.holoMaps 80
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers080,holoSigns080) (by decide +kernel)

theorem holo_representative_code080 : directData.holoMaps[80]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers080 holoSigns080 holo_map_data_code080

theorem holo_numbers_code080 : directData.holoMaps[80]!.pairNumbers = holoNumbers080 :=
  map_numbers_of_tuple _ 2 holoNumbers080 holoSigns080 holo_map_data_code080

theorem holo_signs_code080 : directData.holoMaps[80]!.signs = holoSigns080 :=
  map_signs_of_tuple _ 2 holoNumbers080 holoSigns080 holo_map_data_code080

theorem holo_dimension_code080 :
    ((holoCoordinates directData).gram 80).dimension = 14 :=
  holo_dimension_of_queries directData 80 2 14
    holo_representative_code080 holo_gram_dimension002

theorem holo_shape_code080 :
    directData.holoMaps[80]!.representative < 5 ∧
      directData.holoMaps[80]!.signs.size = directData.holoMaps[80]!.pairNumbers.size ∧
      directData.holoMaps[80]!.pairNumbers.size =
        ((holoCoordinates directData).gram 80).dimension := by
  apply holo_shape_of_queries directData 80 2 14
    holo_representative_code080 (by decide)
  · rw [holo_signs_code080]
    decide
  · rw [holo_numbers_code080]
    decide
  · exact holo_gram_dimension002

def mixedNumbers080 : Array Nat := #[63, 861, 929, 997, 1065, 1538, 2008, 2478, 597, 330, 3831, 3899, 3967, 4035, 4310, 4384, 4458, 4221, 4158, 4095, 3192, 3588, 3525, 3459, 2532, 2928, 2865, 2799]
def mixedSigns080 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code080 :
    (directData.mixedMaps[80]!.representative,
      directData.mixedMaps[80]!.pairNumbers,
      directData.mixedMaps[80]!.signs) =
        (2,mixedNumbers080,mixedSigns080) := by
  exact projection_of_list_query directData.mixedMaps 80
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers080,mixedSigns080) (by decide +kernel)

theorem mixed_representative_code080 : directData.mixedMaps[80]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers080 mixedSigns080 mixed_map_data_code080

theorem mixed_numbers_code080 : directData.mixedMaps[80]!.pairNumbers = mixedNumbers080 :=
  map_numbers_of_tuple _ 2 mixedNumbers080 mixedSigns080 mixed_map_data_code080

theorem mixed_signs_code080 : directData.mixedMaps[80]!.signs = mixedSigns080 :=
  map_signs_of_tuple _ 2 mixedNumbers080 mixedSigns080 mixed_map_data_code080

theorem mixed_dimension_code080 :
    ((mixedCoordinates directData).gram 80).dimension = 28 :=
  mixed_dimension_of_queries directData 80 2 28
    mixed_representative_code080 mixed_gram_dimension002

theorem mixed_shape_code080 :
    directData.mixedMaps[80]!.representative < 5 ∧
      directData.mixedMaps[80]!.signs.size = directData.mixedMaps[80]!.pairNumbers.size ∧
      directData.mixedMaps[80]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 80).dimension := by
  apply mixed_shape_of_queries directData 80 2 28
    mixed_representative_code080 (by decide)
  · rw [mixed_signs_code080]
    decide
  · rw [mixed_numbers_code080]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
