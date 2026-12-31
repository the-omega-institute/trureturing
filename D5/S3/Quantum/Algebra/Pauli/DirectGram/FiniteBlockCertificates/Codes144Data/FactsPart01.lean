/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes144Data/FactsPart01.holo_map_data_code155
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers155 : Array Nat := #[185, 985, 1082, 1036, 1131, 1406, 1671, 1897, 2017]
def holoSigns155 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code155 :
    (directData.holoMaps[155]!.representative,
      directData.holoMaps[155]!.pairNumbers,
      directData.holoMaps[155]!.signs) =
        (3,holoNumbers155,holoSigns155) := by
  exact projection_of_list_query directData.holoMaps 155
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers155,holoSigns155) (by decide +kernel)

theorem holo_representative_code155 : directData.holoMaps[155]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers155 holoSigns155 holo_map_data_code155

theorem holo_numbers_code155 : directData.holoMaps[155]!.pairNumbers = holoNumbers155 :=
  map_numbers_of_tuple _ 3 holoNumbers155 holoSigns155 holo_map_data_code155

theorem holo_signs_code155 : directData.holoMaps[155]!.signs = holoSigns155 :=
  map_signs_of_tuple _ 3 holoNumbers155 holoSigns155 holo_map_data_code155

theorem holo_dimension_code155 :
    ((holoCoordinates directData).gram 155).dimension = 9 :=
  holo_dimension_of_queries directData 155 3 9
    holo_representative_code155 holo_gram_dimension003

theorem holo_shape_code155 :
    directData.holoMaps[155]!.representative < 5 ∧
      directData.holoMaps[155]!.signs.size = directData.holoMaps[155]!.pairNumbers.size ∧
      directData.holoMaps[155]!.pairNumbers.size =
        ((holoCoordinates directData).gram 155).dimension := by
  apply holo_shape_of_queries directData 155 3 9
    holo_representative_code155 (by decide)
  · rw [holo_signs_code155]
    decide
  · rw [holo_numbers_code155]
    decide
  · exact holo_gram_dimension003

def mixedNumbers155 : Array Nat := #[188, 1121, 1253, 1189, 1321, 1731, 2199, 3167, 3299, 3235, 3367, 3620, 3717, 3777, 2677, 3007, 3997, 4327]
def mixedSigns155 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code155 :
    (directData.mixedMaps[155]!.representative,
      directData.mixedMaps[155]!.pairNumbers,
      directData.mixedMaps[155]!.signs) =
        (3,mixedNumbers155,mixedSigns155) := by
  exact projection_of_list_query directData.mixedMaps 155
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers155,mixedSigns155) (by decide +kernel)

theorem mixed_representative_code155 : directData.mixedMaps[155]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers155 mixedSigns155 mixed_map_data_code155

theorem mixed_numbers_code155 : directData.mixedMaps[155]!.pairNumbers = mixedNumbers155 :=
  map_numbers_of_tuple _ 3 mixedNumbers155 mixedSigns155 mixed_map_data_code155

theorem mixed_signs_code155 : directData.mixedMaps[155]!.signs = mixedSigns155 :=
  map_signs_of_tuple _ 3 mixedNumbers155 mixedSigns155 mixed_map_data_code155

theorem mixed_dimension_code155 :
    ((mixedCoordinates directData).gram 155).dimension = 18 :=
  mixed_dimension_of_queries directData 155 3 18
    mixed_representative_code155 mixed_gram_dimension003

theorem mixed_shape_code155 :
    directData.mixedMaps[155]!.representative < 5 ∧
      directData.mixedMaps[155]!.signs.size = directData.mixedMaps[155]!.pairNumbers.size ∧
      directData.mixedMaps[155]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 155).dimension := by
  apply mixed_shape_of_queries directData 155 3 18
    mixed_representative_code155 (by decide)
  · rw [mixed_signs_code155]
    decide
  · rw [mixed_numbers_code155]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers156 : Array Nat := #[192, 317, 438, 380, 499, 678, 895, 1935, 1884]
def holoSigns156 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code156 :
    (directData.holoMaps[156]!.representative,
      directData.holoMaps[156]!.pairNumbers,
      directData.holoMaps[156]!.signs) =
        (3,holoNumbers156,holoSigns156) := by
  exact projection_of_list_query directData.holoMaps 156
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers156,holoSigns156) (by decide +kernel)

theorem holo_representative_code156 : directData.holoMaps[156]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers156 holoSigns156 holo_map_data_code156

theorem holo_numbers_code156 : directData.holoMaps[156]!.pairNumbers = holoNumbers156 :=
  map_numbers_of_tuple _ 3 holoNumbers156 holoSigns156 holo_map_data_code156

theorem holo_signs_code156 : directData.holoMaps[156]!.signs = holoSigns156 :=
  map_signs_of_tuple _ 3 holoNumbers156 holoSigns156 holo_map_data_code156

theorem holo_dimension_code156 :
    ((holoCoordinates directData).gram 156).dimension = 9 :=
  holo_dimension_of_queries directData 156 3 9
    holo_representative_code156 holo_gram_dimension003

theorem holo_shape_code156 :
    directData.holoMaps[156]!.representative < 5 ∧
      directData.holoMaps[156]!.signs.size = directData.holoMaps[156]!.pairNumbers.size ∧
      directData.holoMaps[156]!.pairNumbers.size =
        ((holoCoordinates directData).gram 156).dimension := by
  apply holo_shape_of_queries directData 156 3 9
    holo_representative_code156 (by decide)
  · rw [holo_signs_code156]
    decide
  · rw [holo_numbers_code156]
    decide
  · exact holo_gram_dimension003

def mixedNumbers156 : Array Nat := #[195, 327, 459, 395, 527, 733, 1000, 3825, 3957, 3893, 4025, 4089, 4168, 4231, 3324, 3456, 2664, 2796]
def mixedSigns156 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code156 :
    (directData.mixedMaps[156]!.representative,
      directData.mixedMaps[156]!.pairNumbers,
      directData.mixedMaps[156]!.signs) =
        (3,mixedNumbers156,mixedSigns156) := by
  exact projection_of_list_query directData.mixedMaps 156
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers156,mixedSigns156) (by decide +kernel)

theorem mixed_representative_code156 : directData.mixedMaps[156]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers156 mixedSigns156 mixed_map_data_code156

theorem mixed_numbers_code156 : directData.mixedMaps[156]!.pairNumbers = mixedNumbers156 :=
  map_numbers_of_tuple _ 3 mixedNumbers156 mixedSigns156 mixed_map_data_code156

theorem mixed_signs_code156 : directData.mixedMaps[156]!.signs = mixedSigns156 :=
  map_signs_of_tuple _ 3 mixedNumbers156 mixedSigns156 mixed_map_data_code156

theorem mixed_dimension_code156 :
    ((mixedCoordinates directData).gram 156).dimension = 18 :=
  mixed_dimension_of_queries directData 156 3 18
    mixed_representative_code156 mixed_gram_dimension003

theorem mixed_shape_code156 :
    directData.mixedMaps[156]!.representative < 5 ∧
      directData.mixedMaps[156]!.signs.size = directData.mixedMaps[156]!.pairNumbers.size ∧
      directData.mixedMaps[156]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 156).dimension := by
  apply mixed_shape_of_queries directData 156 3 18
    mixed_representative_code156 (by decide)
  · rw [mixed_signs_code156]
    decide
  · rw [mixed_numbers_code156]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers157 : Array Nat := #[182, 307, 428, 370, 489, 668, 885, 1894, 1945]
def holoSigns157 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code157 :
    (directData.holoMaps[157]!.representative,
      directData.holoMaps[157]!.pairNumbers,
      directData.holoMaps[157]!.signs) =
        (3,holoNumbers157,holoSigns157) := by
  exact projection_of_list_query directData.holoMaps 157
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers157,holoSigns157) (by decide +kernel)

theorem holo_representative_code157 : directData.holoMaps[157]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers157 holoSigns157 holo_map_data_code157

theorem holo_numbers_code157 : directData.holoMaps[157]!.pairNumbers = holoNumbers157 :=
  map_numbers_of_tuple _ 3 holoNumbers157 holoSigns157 holo_map_data_code157

theorem holo_signs_code157 : directData.holoMaps[157]!.signs = holoSigns157 :=
  map_signs_of_tuple _ 3 holoNumbers157 holoSigns157 holo_map_data_code157

theorem holo_dimension_code157 :
    ((holoCoordinates directData).gram 157).dimension = 9 :=
  holo_dimension_of_queries directData 157 3 9
    holo_representative_code157 holo_gram_dimension003

theorem holo_shape_code157 :
    directData.holoMaps[157]!.representative < 5 ∧
      directData.holoMaps[157]!.signs.size = directData.holoMaps[157]!.pairNumbers.size ∧
      directData.holoMaps[157]!.pairNumbers.size =
        ((holoCoordinates directData).gram 157).dimension := by
  apply holo_shape_of_queries directData 157 3 9
    holo_representative_code157 (by decide)
  · rw [holo_signs_code157]
    decide
  · rw [holo_numbers_code157]
    decide
  · exact holo_gram_dimension003

def mixedNumbers157 : Array Nat := #[185, 317, 449, 385, 517, 723, 990, 3155, 3287, 3223, 3355, 3419, 3498, 3561, 2674, 2806, 3994, 4126]
def mixedSigns157 : Array Int := #[1, 1, 1, (-1), (-1), 1, 1, 1, 1, (-1), (-1), 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code157 :
    (directData.mixedMaps[157]!.representative,
      directData.mixedMaps[157]!.pairNumbers,
      directData.mixedMaps[157]!.signs) =
        (3,mixedNumbers157,mixedSigns157) := by
  exact projection_of_list_query directData.mixedMaps 157
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers157,mixedSigns157) (by decide +kernel)

theorem mixed_representative_code157 : directData.mixedMaps[157]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers157 mixedSigns157 mixed_map_data_code157

theorem mixed_numbers_code157 : directData.mixedMaps[157]!.pairNumbers = mixedNumbers157 :=
  map_numbers_of_tuple _ 3 mixedNumbers157 mixedSigns157 mixed_map_data_code157

theorem mixed_signs_code157 : directData.mixedMaps[157]!.signs = mixedSigns157 :=
  map_signs_of_tuple _ 3 mixedNumbers157 mixedSigns157 mixed_map_data_code157

theorem mixed_dimension_code157 :
    ((mixedCoordinates directData).gram 157).dimension = 18 :=
  mixed_dimension_of_queries directData 157 3 18
    mixed_representative_code157 mixed_gram_dimension003

theorem mixed_shape_code157 :
    directData.mixedMaps[157]!.representative < 5 ∧
      directData.mixedMaps[157]!.signs.size = directData.mixedMaps[157]!.pairNumbers.size ∧
      directData.mixedMaps[157]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 157).dimension := by
  apply mixed_shape_of_queries directData 157 3 18
    mixed_representative_code157 (by decide)
  · rw [mixed_signs_code157]
    decide
  · rw [mixed_numbers_code157]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers158 : Array Nat := #[445, 1096, 1189]
def holoSigns158 : Array Int := #[1, 1, 1]

theorem holo_map_data_code158 :
    (directData.holoMaps[158]!.representative,
      directData.holoMaps[158]!.pairNumbers,
      directData.holoMaps[158]!.signs) =
        (4,holoNumbers158,holoSigns158) := by
  exact projection_of_list_query directData.holoMaps 158
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers158,holoSigns158) (by decide +kernel)

theorem holo_representative_code158 : directData.holoMaps[158]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers158 holoSigns158 holo_map_data_code158

theorem holo_numbers_code158 : directData.holoMaps[158]!.pairNumbers = holoNumbers158 :=
  map_numbers_of_tuple _ 4 holoNumbers158 holoSigns158 holo_map_data_code158

theorem holo_signs_code158 : directData.holoMaps[158]!.signs = holoSigns158 :=
  map_signs_of_tuple _ 4 holoNumbers158 holoSigns158 holo_map_data_code158

theorem holo_dimension_code158 :
    ((holoCoordinates directData).gram 158).dimension = 3 :=
  holo_dimension_of_queries directData 158 4 3
    holo_representative_code158 holo_gram_dimension004

theorem holo_shape_code158 :
    directData.holoMaps[158]!.representative < 5 ∧
      directData.holoMaps[158]!.signs.size = directData.holoMaps[158]!.pairNumbers.size ∧
      directData.holoMaps[158]!.pairNumbers.size =
        ((holoCoordinates directData).gram 158).dimension := by
  apply holo_shape_of_queries directData 158 4 3
    holo_representative_code158 (by decide)
  · rw [holo_signs_code158]
    decide
  · rw [holo_numbers_code158]
    decide
  · exact holo_gram_dimension004

def mixedNumbers158 : Array Nat := #[466, 1267, 1399, 3973, 4105, 4294]
def mixedSigns158 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code158 :
    (directData.mixedMaps[158]!.representative,
      directData.mixedMaps[158]!.pairNumbers,
      directData.mixedMaps[158]!.signs) =
        (4,mixedNumbers158,mixedSigns158) := by
  exact projection_of_list_query directData.mixedMaps 158
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers158,mixedSigns158) (by decide +kernel)

theorem mixed_representative_code158 : directData.mixedMaps[158]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers158 mixedSigns158 mixed_map_data_code158

theorem mixed_numbers_code158 : directData.mixedMaps[158]!.pairNumbers = mixedNumbers158 :=
  map_numbers_of_tuple _ 4 mixedNumbers158 mixedSigns158 mixed_map_data_code158

theorem mixed_signs_code158 : directData.mixedMaps[158]!.signs = mixedSigns158 :=
  map_signs_of_tuple _ 4 mixedNumbers158 mixedSigns158 mixed_map_data_code158

theorem mixed_dimension_code158 :
    ((mixedCoordinates directData).gram 158).dimension = 6 :=
  mixed_dimension_of_queries directData 158 4 6
    mixed_representative_code158 mixed_gram_dimension004

theorem mixed_shape_code158 :
    directData.mixedMaps[158]!.representative < 5 ∧
      directData.mixedMaps[158]!.signs.size = directData.mixedMaps[158]!.pairNumbers.size ∧
      directData.mixedMaps[158]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 158).dimension := by
  apply mixed_shape_of_queries directData 158 4 6
    mixed_representative_code158 (by decide)
  · rw [mixed_signs_code158]
    decide
  · rw [mixed_numbers_code158]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers159 : Array Nat := #[435, 1086, 1179]
def holoSigns159 : Array Int := #[1, 1, 1]

theorem holo_map_data_code159 :
    (directData.holoMaps[159]!.representative,
      directData.holoMaps[159]!.pairNumbers,
      directData.holoMaps[159]!.signs) =
        (4,holoNumbers159,holoSigns159) := by
  exact projection_of_list_query directData.holoMaps 159
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers159,holoSigns159) (by decide +kernel)

theorem holo_representative_code159 : directData.holoMaps[159]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers159 holoSigns159 holo_map_data_code159

theorem holo_numbers_code159 : directData.holoMaps[159]!.pairNumbers = holoNumbers159 :=
  map_numbers_of_tuple _ 4 holoNumbers159 holoSigns159 holo_map_data_code159

theorem holo_signs_code159 : directData.holoMaps[159]!.signs = holoSigns159 :=
  map_signs_of_tuple _ 4 holoNumbers159 holoSigns159 holo_map_data_code159

theorem holo_dimension_code159 :
    ((holoCoordinates directData).gram 159).dimension = 3 :=
  holo_dimension_of_queries directData 159 4 3
    holo_representative_code159 holo_gram_dimension004

theorem holo_shape_code159 :
    directData.holoMaps[159]!.representative < 5 ∧
      directData.holoMaps[159]!.signs.size = directData.holoMaps[159]!.pairNumbers.size ∧
      directData.holoMaps[159]!.pairNumbers.size =
        ((holoCoordinates directData).gram 159).dimension := by
  apply holo_shape_of_queries directData 159 4 3
    holo_representative_code159 (by decide)
  · rw [holo_signs_code159]
    decide
  · rw [holo_numbers_code159]
    decide
  · exact holo_gram_dimension004

def mixedNumbers159 : Array Nat := #[456, 1257, 1389, 3303, 3435, 3624]
def mixedSigns159 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code159 :
    (directData.mixedMaps[159]!.representative,
      directData.mixedMaps[159]!.pairNumbers,
      directData.mixedMaps[159]!.signs) =
        (4,mixedNumbers159,mixedSigns159) := by
  exact projection_of_list_query directData.mixedMaps 159
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers159,mixedSigns159) (by decide +kernel)

theorem mixed_representative_code159 : directData.mixedMaps[159]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers159 mixedSigns159 mixed_map_data_code159

theorem mixed_numbers_code159 : directData.mixedMaps[159]!.pairNumbers = mixedNumbers159 :=
  map_numbers_of_tuple _ 4 mixedNumbers159 mixedSigns159 mixed_map_data_code159

theorem mixed_signs_code159 : directData.mixedMaps[159]!.signs = mixedSigns159 :=
  map_signs_of_tuple _ 4 mixedNumbers159 mixedSigns159 mixed_map_data_code159

theorem mixed_dimension_code159 :
    ((mixedCoordinates directData).gram 159).dimension = 6 :=
  mixed_dimension_of_queries directData 159 4 6
    mixed_representative_code159 mixed_gram_dimension004

theorem mixed_shape_code159 :
    directData.mixedMaps[159]!.representative < 5 ∧
      directData.mixedMaps[159]!.signs.size = directData.mixedMaps[159]!.pairNumbers.size ∧
      directData.mixedMaps[159]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 159).dimension := by
  apply mixed_shape_of_queries directData 159 4 6
    mixed_representative_code159 (by decide)
  · rw [mixed_signs_code159]
    decide
  · rw [mixed_numbers_code159]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes144Data
