/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code045Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code045 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/Code045Facts.holo_dimension_code045
   digest: Exact holo_dimension_code045 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers045 : Array Nat := #[366, 1622, 1721]
def holoSigns045 : Array Int := #[1, 1, 1]

theorem holo_map_data_code045 :
    (directData.holoMaps[45]!.representative,
      directData.holoMaps[45]!.pairNumbers,
      directData.holoMaps[45]!.signs) =
        (4,holoNumbers045,holoSigns045) := by
  exact projection_of_list_query directData.holoMaps 45
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers045,holoSigns045) (by decide +kernel)

theorem holo_representative_code045 : directData.holoMaps[45]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers045 holoSigns045 holo_map_data_code045

theorem holo_numbers_code045 : directData.holoMaps[45]!.pairNumbers = holoNumbers045 :=
  map_numbers_of_tuple _ 4 holoNumbers045 holoSigns045 holo_map_data_code045

theorem holo_signs_code045 : directData.holoMaps[45]!.signs = holoSigns045 :=
  map_signs_of_tuple _ 4 holoNumbers045 holoSigns045 holo_map_data_code045

theorem holo_dimension_code045 :
    ((holoCoordinates directData).gram 45).dimension = 3 :=
  holo_dimension_of_queries directData 45 4 3
    holo_representative_code045 holo_gram_dimension004

theorem holo_shape_code045 :
    directData.holoMaps[45]!.representative < 5 ∧
      directData.holoMaps[45]!.signs.size = directData.holoMaps[45]!.pairNumbers.size ∧
      directData.holoMaps[45]!.pairNumbers.size =
        ((holoCoordinates directData).gram 45).dimension := by
  apply holo_shape_of_queries directData 45 4 3
    holo_representative_code045 (by decide)
  · rw [holo_signs_code045]
    decide
  · rw [holo_numbers_code045]
    decide
  · exact holo_gram_dimension004

def mixedNumbers045 : Array Nat := #[381, 2118, 2316, 2580, 2778, 3087]
def mixedSigns045 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code045 :
    (directData.mixedMaps[45]!.representative,
      directData.mixedMaps[45]!.pairNumbers,
      directData.mixedMaps[45]!.signs) =
        (4,mixedNumbers045,mixedSigns045) := by
  exact projection_of_list_query directData.mixedMaps 45
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers045,mixedSigns045) (by decide +kernel)

theorem mixed_representative_code045 : directData.mixedMaps[45]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers045 mixedSigns045 mixed_map_data_code045

theorem mixed_numbers_code045 : directData.mixedMaps[45]!.pairNumbers = mixedNumbers045 :=
  map_numbers_of_tuple _ 4 mixedNumbers045 mixedSigns045 mixed_map_data_code045

theorem mixed_signs_code045 : directData.mixedMaps[45]!.signs = mixedSigns045 :=
  map_signs_of_tuple _ 4 mixedNumbers045 mixedSigns045 mixed_map_data_code045

theorem mixed_dimension_code045 :
    ((mixedCoordinates directData).gram 45).dimension = 6 :=
  mixed_dimension_of_queries directData 45 4 6
    mixed_representative_code045 mixed_gram_dimension004

theorem mixed_shape_code045 :
    directData.mixedMaps[45]!.representative < 5 ∧
      directData.mixedMaps[45]!.signs.size = directData.mixedMaps[45]!.pairNumbers.size ∧
      directData.mixedMaps[45]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 45).dimension := by
  apply mixed_shape_of_queries directData 45 4 6
    mixed_representative_code045 (by decide)
  · rw [mixed_signs_code045]
    decide
  · rw [mixed_numbers_code045]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
