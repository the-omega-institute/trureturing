/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code223Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code223 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/Code223Facts.holo_dimension_code223
   digest: Exact holo_dimension_code223 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers223 : Array Nat := #[669, 1087, 1225]
def holoSigns223 : Array Int := #[1, 1, 1]

theorem holo_map_data_code223 :
    (directData.holoMaps[223]!.representative,
      directData.holoMaps[223]!.pairNumbers,
      directData.holoMaps[223]!.signs) =
        (4,holoNumbers223,holoSigns223) := by
  exact projection_of_list_query directData.holoMaps 223
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers223,holoSigns223) (by decide +kernel)

theorem holo_representative_code223 : directData.holoMaps[223]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers223 holoSigns223 holo_map_data_code223

theorem holo_numbers_code223 : directData.holoMaps[223]!.pairNumbers = holoNumbers223 :=
  map_numbers_of_tuple _ 4 holoNumbers223 holoSigns223 holo_map_data_code223

theorem holo_signs_code223 : directData.holoMaps[223]!.signs = holoSigns223 :=
  map_signs_of_tuple _ 4 holoNumbers223 holoSigns223 holo_map_data_code223

theorem holo_dimension_code223 :
    ((holoCoordinates directData).gram 223).dimension = 3 :=
  holo_dimension_of_queries directData 223 4 3
    holo_representative_code223 holo_gram_dimension004

theorem holo_shape_code223 :
    directData.holoMaps[223]!.representative < 5 ∧
      directData.holoMaps[223]!.signs.size = directData.holoMaps[223]!.pairNumbers.size ∧
      directData.holoMaps[223]!.pairNumbers.size =
        ((holoCoordinates directData).gram 223).dimension := by
  apply holo_shape_of_queries directData 223 4 3
    holo_representative_code223 (by decide)
  · rw [holo_signs_code223]
    decide
  · rw [holo_numbers_code223]
    decide
  · exact holo_gram_dimension004

def mixedNumbers223 : Array Nat := #[724, 1258, 1456, 3304, 3502, 3628]
def mixedSigns223 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code223 :
    (directData.mixedMaps[223]!.representative,
      directData.mixedMaps[223]!.pairNumbers,
      directData.mixedMaps[223]!.signs) =
        (4,mixedNumbers223,mixedSigns223) := by
  exact projection_of_list_query directData.mixedMaps 223
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers223,mixedSigns223) (by decide +kernel)

theorem mixed_representative_code223 : directData.mixedMaps[223]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers223 mixedSigns223 mixed_map_data_code223

theorem mixed_numbers_code223 : directData.mixedMaps[223]!.pairNumbers = mixedNumbers223 :=
  map_numbers_of_tuple _ 4 mixedNumbers223 mixedSigns223 mixed_map_data_code223

theorem mixed_signs_code223 : directData.mixedMaps[223]!.signs = mixedSigns223 :=
  map_signs_of_tuple _ 4 mixedNumbers223 mixedSigns223 mixed_map_data_code223

theorem mixed_dimension_code223 :
    ((mixedCoordinates directData).gram 223).dimension = 6 :=
  mixed_dimension_of_queries directData 223 4 6
    mixed_representative_code223 mixed_gram_dimension004

theorem mixed_shape_code223 :
    directData.mixedMaps[223]!.representative < 5 ∧
      directData.mixedMaps[223]!.signs.size = directData.mixedMaps[223]!.pairNumbers.size ∧
      directData.mixedMaps[223]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 223).dimension := by
  apply mixed_shape_of_queries directData 223 4 6
    mixed_representative_code223 (by decide)
  · rw [mixed_signs_code223]
    decide
  · rw [mixed_numbers_code223]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
