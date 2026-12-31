/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code173Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code173 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160Data/Code173Facts.holo_dimension_code173
   digest: Exact holo_dimension_code173 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers173 : Array Nat := #[427, 1657, 1722]
def holoSigns173 : Array Int := #[1, 1, 1]

theorem holo_map_data_code173 :
    (directData.holoMaps[173]!.representative,
      directData.holoMaps[173]!.pairNumbers,
      directData.holoMaps[173]!.signs) =
        (4,holoNumbers173,holoSigns173) := by
  exact projection_of_list_query directData.holoMaps 173
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers173,holoSigns173) (by decide +kernel)

theorem holo_representative_code173 : directData.holoMaps[173]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers173 holoSigns173 holo_map_data_code173

theorem holo_numbers_code173 : directData.holoMaps[173]!.pairNumbers = holoNumbers173 :=
  map_numbers_of_tuple _ 4 holoNumbers173 holoSigns173 holo_map_data_code173

theorem holo_signs_code173 : directData.holoMaps[173]!.signs = holoSigns173 :=
  map_signs_of_tuple _ 4 holoNumbers173 holoSigns173 holo_map_data_code173

theorem holo_dimension_code173 :
    ((holoCoordinates directData).gram 173).dimension = 3 :=
  holo_dimension_of_queries directData 173 4 3
    holo_representative_code173 holo_gram_dimension004

theorem holo_shape_code173 :
    directData.holoMaps[173]!.representative < 5 ∧
      directData.holoMaps[173]!.signs.size = directData.holoMaps[173]!.pairNumbers.size ∧
      directData.holoMaps[173]!.pairNumbers.size =
        ((holoCoordinates directData).gram 173).dimension := by
  apply holo_shape_of_queries directData 173 4 3
    holo_representative_code173 (by decide)
  · rw [holo_signs_code173]
    decide
  · rw [holo_numbers_code173]
    decide
  · exact holo_gram_dimension004

def mixedNumbers173 : Array Nat := #[448, 2185, 2317, 2647, 2779, 3088]
def mixedSigns173 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code173 :
    (directData.mixedMaps[173]!.representative,
      directData.mixedMaps[173]!.pairNumbers,
      directData.mixedMaps[173]!.signs) =
        (4,mixedNumbers173,mixedSigns173) := by
  exact projection_of_list_query directData.mixedMaps 173
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers173,mixedSigns173) (by decide +kernel)

theorem mixed_representative_code173 : directData.mixedMaps[173]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers173 mixedSigns173 mixed_map_data_code173

theorem mixed_numbers_code173 : directData.mixedMaps[173]!.pairNumbers = mixedNumbers173 :=
  map_numbers_of_tuple _ 4 mixedNumbers173 mixedSigns173 mixed_map_data_code173

theorem mixed_signs_code173 : directData.mixedMaps[173]!.signs = mixedSigns173 :=
  map_signs_of_tuple _ 4 mixedNumbers173 mixedSigns173 mixed_map_data_code173

theorem mixed_dimension_code173 :
    ((mixedCoordinates directData).gram 173).dimension = 6 :=
  mixed_dimension_of_queries directData 173 4 6
    mixed_representative_code173 mixed_gram_dimension004

theorem mixed_shape_code173 :
    directData.mixedMaps[173]!.representative < 5 ∧
      directData.mixedMaps[173]!.signs.size = directData.mixedMaps[173]!.pairNumbers.size ∧
      directData.mixedMaps[173]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 173).dimension := by
  apply mixed_shape_of_queries directData 173 4 6
    mixed_representative_code173 (by decide)
  · rw [mixed_signs_code173]
    decide
  · rw [mixed_numbers_code173]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes160Data
