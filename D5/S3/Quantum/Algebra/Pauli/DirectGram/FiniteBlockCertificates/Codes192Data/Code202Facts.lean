/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code202Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code202 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/Code202Facts.holo_dimension_code202
   digest: Exact holo_dimension_code202 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers202 : Array Nat := #[153, 744, 849, 799, 902, 635, 402, 1386, 1540]
def holoSigns202 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code202 :
    (directData.holoMaps[202]!.representative,
      directData.holoMaps[202]!.pairNumbers,
      directData.holoMaps[202]!.signs) =
        (3,holoNumbers202,holoSigns202) := by
  exact projection_of_list_query directData.holoMaps 202
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers202,holoSigns202) (by decide +kernel)

theorem holo_representative_code202 : directData.holoMaps[202]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers202 holoSigns202 holo_map_data_code202

theorem holo_numbers_code202 : directData.holoMaps[202]!.pairNumbers = holoNumbers202 :=
  map_numbers_of_tuple _ 3 holoNumbers202 holoSigns202 holo_map_data_code202

theorem holo_signs_code202 : directData.holoMaps[202]!.signs = holoSigns202 :=
  map_signs_of_tuple _ 3 holoNumbers202 holoSigns202 holo_map_data_code202

theorem holo_dimension_code202 :
    ((holoCoordinates directData).gram 202).dimension = 9 :=
  holo_dimension_of_queries directData 202 3 9
    holo_representative_code202 holo_gram_dimension003

theorem holo_shape_code202 :
    directData.holoMaps[202]!.representative < 5 ∧
      directData.holoMaps[202]!.signs.size = directData.holoMaps[202]!.pairNumbers.size ∧
      directData.holoMaps[202]!.pairNumbers.size =
        ((holoCoordinates directData).gram 202).dimension := by
  apply holo_shape_of_queries directData 202 3 9
    holo_representative_code202 (by decide)
  · rw [holo_signs_code202]
    decide
  · rw [holo_numbers_code202]
    decide
  · exact holo_gram_dimension003

def mixedNumbers202 : Array Nat := #[156, 822, 954, 890, 1022, 690, 423, 1086, 1218, 1154, 1286, 1476, 1413, 1350, 1711, 1975, 2173, 2437]
def mixedSigns202 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code202 :
    (directData.mixedMaps[202]!.representative,
      directData.mixedMaps[202]!.pairNumbers,
      directData.mixedMaps[202]!.signs) =
        (3,mixedNumbers202,mixedSigns202) := by
  exact projection_of_list_query directData.mixedMaps 202
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers202,mixedSigns202) (by decide +kernel)

theorem mixed_representative_code202 : directData.mixedMaps[202]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers202 mixedSigns202 mixed_map_data_code202

theorem mixed_numbers_code202 : directData.mixedMaps[202]!.pairNumbers = mixedNumbers202 :=
  map_numbers_of_tuple _ 3 mixedNumbers202 mixedSigns202 mixed_map_data_code202

theorem mixed_signs_code202 : directData.mixedMaps[202]!.signs = mixedSigns202 :=
  map_signs_of_tuple _ 3 mixedNumbers202 mixedSigns202 mixed_map_data_code202

theorem mixed_dimension_code202 :
    ((mixedCoordinates directData).gram 202).dimension = 18 :=
  mixed_dimension_of_queries directData 202 3 18
    mixed_representative_code202 mixed_gram_dimension003

theorem mixed_shape_code202 :
    directData.mixedMaps[202]!.representative < 5 ∧
      directData.mixedMaps[202]!.signs.size = directData.mixedMaps[202]!.pairNumbers.size ∧
      directData.mixedMaps[202]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 202).dimension := by
  apply mixed_shape_of_queries directData 202 3 18
    mixed_representative_code202 (by decide)
  · rw [mixed_signs_code202]
    decide
  · rw [mixed_numbers_code202]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
