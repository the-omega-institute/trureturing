/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/FactsPart01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/FactsPart01.holo_map_data_code203
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers203 : Array Nat := #[877, 1078, 1260]
def holoSigns203 : Array Int := #[1, 1, 1]

theorem holo_map_data_code203 :
    (directData.holoMaps[203]!.representative,
      directData.holoMaps[203]!.pairNumbers,
      directData.holoMaps[203]!.signs) =
        (4,holoNumbers203,holoSigns203) := by
  exact projection_of_list_query directData.holoMaps 203
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers203,holoSigns203) (by decide +kernel)

theorem holo_representative_code203 : directData.holoMaps[203]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers203 holoSigns203 holo_map_data_code203

theorem holo_numbers_code203 : directData.holoMaps[203]!.pairNumbers = holoNumbers203 :=
  map_numbers_of_tuple _ 4 holoNumbers203 holoSigns203 holo_map_data_code203

theorem holo_signs_code203 : directData.holoMaps[203]!.signs = holoSigns203 :=
  map_signs_of_tuple _ 4 holoNumbers203 holoSigns203 holo_map_data_code203

theorem holo_dimension_code203 :
    ((holoCoordinates directData).gram 203).dimension = 3 :=
  holo_dimension_of_queries directData 203 4 3
    holo_representative_code203 holo_gram_dimension004

theorem holo_shape_code203 :
    directData.holoMaps[203]!.representative < 5 ∧
      directData.holoMaps[203]!.signs.size = directData.holoMaps[203]!.pairNumbers.size ∧
      directData.holoMaps[203]!.pairNumbers.size =
        ((holoCoordinates directData).gram 203).dimension := by
  apply holo_shape_of_queries directData 203 4 3
    holo_representative_code203 (by decide)
  · rw [holo_signs_code203]
    decide
  · rw [holo_numbers_code203]
    decide
  · exact holo_gram_dimension004

def mixedNumbers203 : Array Nat := #[982, 1249, 1513, 2635, 2899, 2962]
def mixedSigns203 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code203 :
    (directData.mixedMaps[203]!.representative,
      directData.mixedMaps[203]!.pairNumbers,
      directData.mixedMaps[203]!.signs) =
        (4,mixedNumbers203,mixedSigns203) := by
  exact projection_of_list_query directData.mixedMaps 203
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers203,mixedSigns203) (by decide +kernel)

theorem mixed_representative_code203 : directData.mixedMaps[203]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers203 mixedSigns203 mixed_map_data_code203

theorem mixed_numbers_code203 : directData.mixedMaps[203]!.pairNumbers = mixedNumbers203 :=
  map_numbers_of_tuple _ 4 mixedNumbers203 mixedSigns203 mixed_map_data_code203

theorem mixed_signs_code203 : directData.mixedMaps[203]!.signs = mixedSigns203 :=
  map_signs_of_tuple _ 4 mixedNumbers203 mixedSigns203 mixed_map_data_code203

theorem mixed_dimension_code203 :
    ((mixedCoordinates directData).gram 203).dimension = 6 :=
  mixed_dimension_of_queries directData 203 4 6
    mixed_representative_code203 mixed_gram_dimension004

theorem mixed_shape_code203 :
    directData.mixedMaps[203]!.representative < 5 ∧
      directData.mixedMaps[203]!.signs.size = directData.mixedMaps[203]!.pairNumbers.size ∧
      directData.mixedMaps[203]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 203).dimension := by
  apply mixed_shape_of_queries directData 203 4 6
    mixed_representative_code203 (by decide)
  · rw [mixed_signs_code203]
    decide
  · rw [mixed_numbers_code203]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers204 : Array Nat := #[10, 139, 1056, 1378, 1651, 1875, 2110, 2245, 77, 204, 272, 393, 335, 454]
def holoSigns204 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code204 :
    (directData.holoMaps[204]!.representative,
      directData.holoMaps[204]!.pairNumbers,
      directData.holoMaps[204]!.signs) =
        (2,holoNumbers204,holoSigns204) := by
  exact projection_of_list_query directData.holoMaps 204
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers204,holoSigns204) (by decide +kernel)

theorem holo_representative_code204 : directData.holoMaps[204]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers204 holoSigns204 holo_map_data_code204

theorem holo_numbers_code204 : directData.holoMaps[204]!.pairNumbers = holoNumbers204 :=
  map_numbers_of_tuple _ 2 holoNumbers204 holoSigns204 holo_map_data_code204

theorem holo_signs_code204 : directData.holoMaps[204]!.signs = holoSigns204 :=
  map_signs_of_tuple _ 2 holoNumbers204 holoSigns204 holo_map_data_code204

theorem holo_dimension_code204 :
    ((holoCoordinates directData).gram 204).dimension = 14 :=
  holo_dimension_of_queries directData 204 2 14
    holo_representative_code204 holo_gram_dimension002

theorem holo_shape_code204 :
    directData.holoMaps[204]!.representative < 5 ∧
      directData.holoMaps[204]!.signs.size = directData.holoMaps[204]!.pairNumbers.size ∧
      directData.holoMaps[204]!.pairNumbers.size =
        ((holoCoordinates directData).gram 204).dimension := by
  apply holo_shape_of_queries directData 204 2 14
    holo_representative_code204 (by decide)
  · rw [holo_signs_code204]
    decide
  · rw [holo_numbers_code204]
    decide
  · exact holo_gram_dimension002

def mixedNumbers204 : Array Nat := #[10, 142, 1227, 1703, 2179, 2655, 3335, 4015, 78, 210, 538, 1425, 1901, 2377, 2853, 3533, 4213, 670, 606, 738, 282, 414, 350, 482, 810, 942, 878, 1010]
def mixedSigns204 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code204 :
    (directData.mixedMaps[204]!.representative,
      directData.mixedMaps[204]!.pairNumbers,
      directData.mixedMaps[204]!.signs) =
        (2,mixedNumbers204,mixedSigns204) := by
  exact projection_of_list_query directData.mixedMaps 204
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers204,mixedSigns204) (by decide +kernel)

theorem mixed_representative_code204 : directData.mixedMaps[204]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers204 mixedSigns204 mixed_map_data_code204

theorem mixed_numbers_code204 : directData.mixedMaps[204]!.pairNumbers = mixedNumbers204 :=
  map_numbers_of_tuple _ 2 mixedNumbers204 mixedSigns204 mixed_map_data_code204

theorem mixed_signs_code204 : directData.mixedMaps[204]!.signs = mixedSigns204 :=
  map_signs_of_tuple _ 2 mixedNumbers204 mixedSigns204 mixed_map_data_code204

theorem mixed_dimension_code204 :
    ((mixedCoordinates directData).gram 204).dimension = 28 :=
  mixed_dimension_of_queries directData 204 2 28
    mixed_representative_code204 mixed_gram_dimension002

theorem mixed_shape_code204 :
    directData.mixedMaps[204]!.representative < 5 ∧
      directData.mixedMaps[204]!.signs.size = directData.mixedMaps[204]!.pairNumbers.size ∧
      directData.mixedMaps[204]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 204).dimension := by
  apply mixed_shape_of_queries directData 204 2 28
    mixed_representative_code204 (by decide)
  · rw [mixed_signs_code204]
    decide
  · rw [mixed_numbers_code204]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers205 : Array Nat := #[173, 539, 652, 598, 709, 424, 874, 2120, 2165]
def holoSigns205 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code205 :
    (directData.holoMaps[205]!.representative,
      directData.holoMaps[205]!.pairNumbers,
      directData.holoMaps[205]!.signs) =
        (3,holoNumbers205,holoSigns205) := by
  exact projection_of_list_query directData.holoMaps 205
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers205,holoSigns205) (by decide +kernel)

theorem holo_representative_code205 : directData.holoMaps[205]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers205 holoSigns205 holo_map_data_code205

theorem holo_numbers_code205 : directData.holoMaps[205]!.pairNumbers = holoNumbers205 :=
  map_numbers_of_tuple _ 3 holoNumbers205 holoSigns205 holo_map_data_code205

theorem holo_signs_code205 : directData.holoMaps[205]!.signs = holoSigns205 :=
  map_signs_of_tuple _ 3 holoNumbers205 holoSigns205 holo_map_data_code205

theorem holo_dimension_code205 :
    ((holoCoordinates directData).gram 205).dimension = 9 :=
  holo_dimension_of_queries directData 205 3 9
    holo_representative_code205 holo_gram_dimension003

theorem holo_shape_code205 :
    directData.holoMaps[205]!.representative < 5 ∧
      directData.holoMaps[205]!.signs.size = directData.holoMaps[205]!.pairNumbers.size ∧
      directData.holoMaps[205]!.pairNumbers.size =
        ((holoCoordinates directData).gram 205).dimension := by
  apply holo_shape_of_queries directData 205 3 9
    holo_representative_code205 (by decide)
  · rw [holo_signs_code205]
    decide
  · rw [holo_numbers_code205]
    decide
  · exact holo_gram_dimension003

def mixedNumbers205 : Array Nat := #[176, 575, 707, 643, 775, 445, 979, 2489, 2621, 2557, 2689, 2816, 2761, 2887, 3345, 3543, 4005, 4203]
def mixedSigns205 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code205 :
    (directData.mixedMaps[205]!.representative,
      directData.mixedMaps[205]!.pairNumbers,
      directData.mixedMaps[205]!.signs) =
        (3,mixedNumbers205,mixedSigns205) := by
  exact projection_of_list_query directData.mixedMaps 205
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers205,mixedSigns205) (by decide +kernel)

theorem mixed_representative_code205 : directData.mixedMaps[205]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers205 mixedSigns205 mixed_map_data_code205

theorem mixed_numbers_code205 : directData.mixedMaps[205]!.pairNumbers = mixedNumbers205 :=
  map_numbers_of_tuple _ 3 mixedNumbers205 mixedSigns205 mixed_map_data_code205

theorem mixed_signs_code205 : directData.mixedMaps[205]!.signs = mixedSigns205 :=
  map_signs_of_tuple _ 3 mixedNumbers205 mixedSigns205 mixed_map_data_code205

theorem mixed_dimension_code205 :
    ((mixedCoordinates directData).gram 205).dimension = 18 :=
  mixed_dimension_of_queries directData 205 3 18
    mixed_representative_code205 mixed_gram_dimension003

theorem mixed_shape_code205 :
    directData.mixedMaps[205]!.representative < 5 ∧
      directData.mixedMaps[205]!.signs.size = directData.mixedMaps[205]!.pairNumbers.size ∧
      directData.mixedMaps[205]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 205).dimension := by
  apply mixed_shape_of_queries directData 205 3 18
    mixed_representative_code205 (by decide)
  · rw [mixed_signs_code205]
    decide
  · rw [mixed_numbers_code205]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers206 : Array Nat := #[152, 518, 631, 577, 688, 403, 853, 1385, 1502]
def holoSigns206 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code206 :
    (directData.holoMaps[206]!.representative,
      directData.holoMaps[206]!.pairNumbers,
      directData.holoMaps[206]!.signs) =
        (3,holoNumbers206,holoSigns206) := by
  exact projection_of_list_query directData.holoMaps 206
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers206,holoSigns206) (by decide +kernel)

theorem holo_representative_code206 : directData.holoMaps[206]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers206 holoSigns206 holo_map_data_code206

theorem holo_numbers_code206 : directData.holoMaps[206]!.pairNumbers = holoNumbers206 :=
  map_numbers_of_tuple _ 3 holoNumbers206 holoSigns206 holo_map_data_code206

theorem holo_signs_code206 : directData.holoMaps[206]!.signs = holoSigns206 :=
  map_signs_of_tuple _ 3 holoNumbers206 holoSigns206 holo_map_data_code206

theorem holo_dimension_code206 :
    ((holoCoordinates directData).gram 206).dimension = 9 :=
  holo_dimension_of_queries directData 206 3 9
    holo_representative_code206 holo_gram_dimension003

theorem holo_shape_code206 :
    directData.holoMaps[206]!.representative < 5 ∧
      directData.holoMaps[206]!.signs.size = directData.holoMaps[206]!.pairNumbers.size ∧
      directData.holoMaps[206]!.pairNumbers.size =
        ((holoCoordinates directData).gram 206).dimension := by
  apply holo_shape_of_queries directData 206 3 9
    holo_representative_code206 (by decide)
  · rw [holo_signs_code206]
    decide
  · rw [holo_numbers_code206]
    decide
  · exact holo_gram_dimension003

def mixedNumbers206 : Array Nat := #[155, 554, 686, 622, 754, 424, 958, 1082, 1214, 1150, 1282, 1409, 1354, 1480, 1710, 1908, 2172, 2370]
def mixedSigns206 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code206 :
    (directData.mixedMaps[206]!.representative,
      directData.mixedMaps[206]!.pairNumbers,
      directData.mixedMaps[206]!.signs) =
        (3,mixedNumbers206,mixedSigns206) := by
  exact projection_of_list_query directData.mixedMaps 206
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers206,mixedSigns206) (by decide +kernel)

theorem mixed_representative_code206 : directData.mixedMaps[206]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers206 mixedSigns206 mixed_map_data_code206

theorem mixed_numbers_code206 : directData.mixedMaps[206]!.pairNumbers = mixedNumbers206 :=
  map_numbers_of_tuple _ 3 mixedNumbers206 mixedSigns206 mixed_map_data_code206

theorem mixed_signs_code206 : directData.mixedMaps[206]!.signs = mixedSigns206 :=
  map_signs_of_tuple _ 3 mixedNumbers206 mixedSigns206 mixed_map_data_code206

theorem mixed_dimension_code206 :
    ((mixedCoordinates directData).gram 206).dimension = 18 :=
  mixed_dimension_of_queries directData 206 3 18
    mixed_representative_code206 mixed_gram_dimension003

theorem mixed_shape_code206 :
    directData.mixedMaps[206]!.representative < 5 ∧
      directData.mixedMaps[206]!.signs.size = directData.mixedMaps[206]!.pairNumbers.size ∧
      directData.mixedMaps[206]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 206).dimension := by
  apply mixed_shape_of_queries directData 206 3 18
    mixed_representative_code206 (by decide)
  · rw [mixed_signs_code206]
    decide
  · rw [mixed_numbers_code206]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers207 : Array Nat := #[659, 1077, 1215]
def holoSigns207 : Array Int := #[1, 1, 1]

theorem holo_map_data_code207 :
    (directData.holoMaps[207]!.representative,
      directData.holoMaps[207]!.pairNumbers,
      directData.holoMaps[207]!.signs) =
        (4,holoNumbers207,holoSigns207) := by
  exact projection_of_list_query directData.holoMaps 207
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers207,holoSigns207) (by decide +kernel)

theorem holo_representative_code207 : directData.holoMaps[207]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers207 holoSigns207 holo_map_data_code207

theorem holo_numbers_code207 : directData.holoMaps[207]!.pairNumbers = holoNumbers207 :=
  map_numbers_of_tuple _ 4 holoNumbers207 holoSigns207 holo_map_data_code207

theorem holo_signs_code207 : directData.holoMaps[207]!.signs = holoSigns207 :=
  map_signs_of_tuple _ 4 holoNumbers207 holoSigns207 holo_map_data_code207

theorem holo_dimension_code207 :
    ((holoCoordinates directData).gram 207).dimension = 3 :=
  holo_dimension_of_queries directData 207 4 3
    holo_representative_code207 holo_gram_dimension004

theorem holo_shape_code207 :
    directData.holoMaps[207]!.representative < 5 ∧
      directData.holoMaps[207]!.signs.size = directData.holoMaps[207]!.pairNumbers.size ∧
      directData.holoMaps[207]!.pairNumbers.size =
        ((holoCoordinates directData).gram 207).dimension := by
  apply holo_shape_of_queries directData 207 4 3
    holo_representative_code207 (by decide)
  · rw [holo_signs_code207]
    decide
  · rw [holo_numbers_code207]
    decide
  · exact holo_gram_dimension004

def mixedNumbers207 : Array Nat := #[714, 1248, 1446, 2634, 2832, 2958]
def mixedSigns207 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code207 :
    (directData.mixedMaps[207]!.representative,
      directData.mixedMaps[207]!.pairNumbers,
      directData.mixedMaps[207]!.signs) =
        (4,mixedNumbers207,mixedSigns207) := by
  exact projection_of_list_query directData.mixedMaps 207
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers207,mixedSigns207) (by decide +kernel)

theorem mixed_representative_code207 : directData.mixedMaps[207]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers207 mixedSigns207 mixed_map_data_code207

theorem mixed_numbers_code207 : directData.mixedMaps[207]!.pairNumbers = mixedNumbers207 :=
  map_numbers_of_tuple _ 4 mixedNumbers207 mixedSigns207 mixed_map_data_code207

theorem mixed_signs_code207 : directData.mixedMaps[207]!.signs = mixedSigns207 :=
  map_signs_of_tuple _ 4 mixedNumbers207 mixedSigns207 mixed_map_data_code207

theorem mixed_dimension_code207 :
    ((mixedCoordinates directData).gram 207).dimension = 6 :=
  mixed_dimension_of_queries directData 207 4 6
    mixed_representative_code207 mixed_gram_dimension004

theorem mixed_shape_code207 :
    directData.mixedMaps[207]!.representative < 5 ∧
      directData.mixedMaps[207]!.signs.size = directData.mixedMaps[207]!.pairNumbers.size ∧
      directData.mixedMaps[207]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 207).dimension := by
  apply mixed_shape_of_queries directData 207 4 6
    mixed_representative_code207 (by decide)
  · rw [mixed_signs_code207]
    decide
  · rw [mixed_numbers_code207]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data
