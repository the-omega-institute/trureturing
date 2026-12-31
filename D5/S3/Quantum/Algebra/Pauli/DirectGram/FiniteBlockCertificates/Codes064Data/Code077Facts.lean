/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code077Facts
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_dimension_code077 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064Data/Code077Facts.holo_dimension_code077
   digest: Exact holo_dimension_code077 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers077 : Array Nat := #[108, 538, 595, 655, 710, 363, 821, 2102, 2164]
def holoSigns077 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code077 :
    (directData.holoMaps[77]!.representative,
      directData.holoMaps[77]!.pairNumbers,
      directData.holoMaps[77]!.signs) =
        (3,holoNumbers077,holoSigns077) := by
  exact projection_of_list_query directData.holoMaps 77
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers077,holoSigns077) (by decide +kernel)

theorem holo_representative_code077 : directData.holoMaps[77]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers077 holoSigns077 holo_map_data_code077

theorem holo_numbers_code077 : directData.holoMaps[77]!.pairNumbers = holoNumbers077 :=
  map_numbers_of_tuple _ 3 holoNumbers077 holoSigns077 holo_map_data_code077

theorem holo_signs_code077 : directData.holoMaps[77]!.signs = holoSigns077 :=
  map_signs_of_tuple _ 3 holoNumbers077 holoSigns077 holo_map_data_code077

theorem holo_dimension_code077 :
    ((holoCoordinates directData).gram 77).dimension = 9 :=
  holo_dimension_of_queries directData 77 3 9
    holo_representative_code077 holo_gram_dimension003

theorem holo_shape_code077 :
    directData.holoMaps[77]!.representative < 5 ∧
      directData.holoMaps[77]!.signs.size = directData.holoMaps[77]!.pairNumbers.size ∧
      directData.holoMaps[77]!.pairNumbers.size =
        ((holoCoordinates directData).gram 77).dimension := by
  apply holo_shape_of_queries directData 77 3 9
    holo_representative_code077 (by decide)
  · rw [holo_signs_code077]
    decide
  · rw [holo_numbers_code077]
    decide
  · exact holo_gram_dimension003

def mixedNumbers077 : Array Nat := #[109, 574, 640, 710, 776, 378, 912, 2488, 2554, 2624, 2690, 2815, 2760, 2886, 3278, 3542, 3938, 4202]
def mixedSigns077 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code077 :
    (directData.mixedMaps[77]!.representative,
      directData.mixedMaps[77]!.pairNumbers,
      directData.mixedMaps[77]!.signs) =
        (3,mixedNumbers077,mixedSigns077) := by
  exact projection_of_list_query directData.mixedMaps 77
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers077,mixedSigns077) (by decide +kernel)

theorem mixed_representative_code077 : directData.mixedMaps[77]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers077 mixedSigns077 mixed_map_data_code077

theorem mixed_numbers_code077 : directData.mixedMaps[77]!.pairNumbers = mixedNumbers077 :=
  map_numbers_of_tuple _ 3 mixedNumbers077 mixedSigns077 mixed_map_data_code077

theorem mixed_signs_code077 : directData.mixedMaps[77]!.signs = mixedSigns077 :=
  map_signs_of_tuple _ 3 mixedNumbers077 mixedSigns077 mixed_map_data_code077

theorem mixed_dimension_code077 :
    ((mixedCoordinates directData).gram 77).dimension = 18 :=
  mixed_dimension_of_queries directData 77 3 18
    mixed_representative_code077 mixed_gram_dimension003

theorem mixed_shape_code077 :
    directData.mixedMaps[77]!.representative < 5 ∧
      directData.mixedMaps[77]!.signs.size = directData.mixedMaps[77]!.pairNumbers.size ∧
      directData.mixedMaps[77]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 77).dimension := by
  apply mixed_shape_of_queries directData 77 3 18
    mixed_representative_code077 (by decide)
  · rw [mixed_signs_code077]
    decide
  · rw [mixed_numbers_code077]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes064Data
