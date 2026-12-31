/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code086Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code086 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes080Data/Code086Facts.holo_dimension_code086
   digest: Exact holo_dimension_code086 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers086 : Array Nat := #[564, 998, 1233, 1193, 1282, 1536, 1780, 2010, 1965]
def holoSigns086 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code086 :
    (directData.holoMaps[86]!.representative,
      directData.holoMaps[86]!.pairNumbers,
      directData.holoMaps[86]!.signs) =
        (3,holoNumbers086,holoSigns086) := by
  exact projection_of_list_query directData.holoMaps 86
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers086,holoSigns086) (by decide +kernel)

theorem holo_representative_code086 : directData.holoMaps[86]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers086 holoSigns086 holo_map_data_code086

theorem holo_numbers_code086 : directData.holoMaps[86]!.pairNumbers = holoNumbers086 :=
  map_numbers_of_tuple _ 3 holoNumbers086 holoSigns086 holo_map_data_code086

theorem holo_signs_code086 : directData.holoMaps[86]!.signs = holoSigns086 :=
  map_signs_of_tuple _ 3 holoNumbers086 holoSigns086 holo_map_data_code086

theorem holo_dimension_code086 :
    ((holoCoordinates directData).gram 86).dimension = 9 :=
  holo_dimension_of_queries directData 86 3 9
    holo_representative_code086 holo_gram_dimension003

theorem holo_shape_code086 :
    directData.holoMaps[86]!.representative < 5 ∧
      directData.holoMaps[86]!.signs.size = directData.holoMaps[86]!.pairNumbers.size ∧
      directData.holoMaps[86]!.pairNumbers.size =
        ((holoCoordinates directData).gram 86).dimension := by
  apply holo_shape_of_queries directData 86 3 9
    holo_representative_code086 (by decide)
  · rw [holo_signs_code086]
    decide
  · rw [holo_numbers_code086]
    decide
  · exact holo_gram_dimension003

def mixedNumbers086 : Array Nat := #[600, 1134, 1464, 1403, 1535, 1942, 2410, 3840, 4170, 4109, 4241, 4296, 4390, 4450, 3528, 3660, 2868, 3000]
def mixedSigns086 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code086 :
    (directData.mixedMaps[86]!.representative,
      directData.mixedMaps[86]!.pairNumbers,
      directData.mixedMaps[86]!.signs) =
        (3,mixedNumbers086,mixedSigns086) := by
  exact projection_of_list_query directData.mixedMaps 86
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers086,mixedSigns086) (by decide +kernel)

theorem mixed_representative_code086 : directData.mixedMaps[86]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers086 mixedSigns086 mixed_map_data_code086

theorem mixed_numbers_code086 : directData.mixedMaps[86]!.pairNumbers = mixedNumbers086 :=
  map_numbers_of_tuple _ 3 mixedNumbers086 mixedSigns086 mixed_map_data_code086

theorem mixed_signs_code086 : directData.mixedMaps[86]!.signs = mixedSigns086 :=
  map_signs_of_tuple _ 3 mixedNumbers086 mixedSigns086 mixed_map_data_code086

theorem mixed_dimension_code086 :
    ((mixedCoordinates directData).gram 86).dimension = 18 :=
  mixed_dimension_of_queries directData 86 3 18
    mixed_representative_code086 mixed_gram_dimension003

theorem mixed_shape_code086 :
    directData.mixedMaps[86]!.representative < 5 ∧
      directData.mixedMaps[86]!.signs.size = directData.mixedMaps[86]!.pairNumbers.size ∧
      directData.mixedMaps[86]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 86).dimension := by
  apply mixed_shape_of_queries directData 86 3 18
    mixed_representative_code086 (by decide)
  · rw [mixed_signs_code086]
    decide
  · rw [mixed_numbers_code086]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes080Data
