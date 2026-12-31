/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code106Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code106 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes096Data/Code106Facts.holo_dimension_code106
   digest: Exact holo_dimension_code106 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers106 : Array Nat := #[95, 750, 803, 859, 910, 585, 348, 1022, 1252]
def holoSigns106 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code106 :
    (directData.holoMaps[106]!.representative,
      directData.holoMaps[106]!.pairNumbers,
      directData.holoMaps[106]!.signs) =
        (3,holoNumbers106,holoSigns106) := by
  exact projection_of_list_query directData.holoMaps 106
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers106,holoSigns106) (by decide +kernel)

theorem holo_representative_code106 : directData.holoMaps[106]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers106 holoSigns106 holo_map_data_code106

theorem holo_numbers_code106 : directData.holoMaps[106]!.pairNumbers = holoNumbers106 :=
  map_numbers_of_tuple _ 3 holoNumbers106 holoSigns106 holo_map_data_code106

theorem holo_signs_code106 : directData.holoMaps[106]!.signs = holoSigns106 :=
  map_signs_of_tuple _ 3 holoNumbers106 holoSigns106 holo_map_data_code106

theorem holo_dimension_code106 :
    ((holoCoordinates directData).gram 106).dimension = 9 :=
  holo_dimension_of_queries directData 106 3 9
    holo_representative_code106 holo_gram_dimension003

theorem holo_shape_code106 :
    directData.holoMaps[106]!.representative < 5 ∧
      directData.holoMaps[106]!.signs.size = directData.holoMaps[106]!.pairNumbers.size ∧
      directData.holoMaps[106]!.pairNumbers.size =
        ((holoCoordinates directData).gram 106).dimension := by
  apply holo_shape_of_queries directData 106 3 9
    holo_representative_code106 (by decide)
  · rw [holo_signs_code106]
    decide
  · rw [holo_numbers_code106]
    decide
  · exact holo_gram_dimension003

def mixedNumbers106 : Array Nat := #[96, 828, 894, 964, 1030, 630, 363, 1554, 1620, 1690, 1756, 1944, 1881, 1818, 1175, 1505, 2099, 2429]
def mixedSigns106 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code106 :
    (directData.mixedMaps[106]!.representative,
      directData.mixedMaps[106]!.pairNumbers,
      directData.mixedMaps[106]!.signs) =
        (3,mixedNumbers106,mixedSigns106) := by
  exact projection_of_list_query directData.mixedMaps 106
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers106,mixedSigns106) (by decide +kernel)

theorem mixed_representative_code106 : directData.mixedMaps[106]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers106 mixedSigns106 mixed_map_data_code106

theorem mixed_numbers_code106 : directData.mixedMaps[106]!.pairNumbers = mixedNumbers106 :=
  map_numbers_of_tuple _ 3 mixedNumbers106 mixedSigns106 mixed_map_data_code106

theorem mixed_signs_code106 : directData.mixedMaps[106]!.signs = mixedSigns106 :=
  map_signs_of_tuple _ 3 mixedNumbers106 mixedSigns106 mixed_map_data_code106

theorem mixed_dimension_code106 :
    ((mixedCoordinates directData).gram 106).dimension = 18 :=
  mixed_dimension_of_queries directData 106 3 18
    mixed_representative_code106 mixed_gram_dimension003

theorem mixed_shape_code106 :
    directData.mixedMaps[106]!.representative < 5 ∧
      directData.mixedMaps[106]!.signs.size = directData.mixedMaps[106]!.pairNumbers.size ∧
      directData.mixedMaps[106]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 106).dimension := by
  apply mixed_shape_of_queries directData 106 3 18
    mixed_representative_code106 (by decide)
  · rw [mixed_signs_code106]
    decide
  · rw [mixed_numbers_code106]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes096Data
