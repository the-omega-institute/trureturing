/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192Data/FactsPart00.holo_map_data_code192
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers192 : Array Nat := #[15, 207, 1105, 1420, 1686, 1903, 2128, 2253, 144, 80, 449, 269, 330, 390]
def holoSigns192 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code192 :
    (directData.holoMaps[192]!.representative,
      directData.holoMaps[192]!.pairNumbers,
      directData.holoMaps[192]!.signs) =
        (2,holoNumbers192,holoSigns192) := by
  exact projection_of_list_query directData.holoMaps 192
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers192,holoSigns192) (by decide +kernel)

theorem holo_representative_code192 : directData.holoMaps[192]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers192 holoSigns192 holo_map_data_code192

theorem holo_numbers_code192 : directData.holoMaps[192]!.pairNumbers = holoNumbers192 :=
  map_numbers_of_tuple _ 2 holoNumbers192 holoSigns192 holo_map_data_code192

theorem holo_signs_code192 : directData.holoMaps[192]!.signs = holoSigns192 :=
  map_signs_of_tuple _ 2 holoNumbers192 holoSigns192 holo_map_data_code192

theorem holo_dimension_code192 :
    ((holoCoordinates directData).gram 192).dimension = 14 :=
  holo_dimension_of_queries directData 192 2 14
    holo_representative_code192 holo_gram_dimension002

theorem holo_shape_code192 :
    directData.holoMaps[192]!.representative < 5 ∧
      directData.holoMaps[192]!.signs.size = directData.holoMaps[192]!.pairNumbers.size ∧
      directData.holoMaps[192]!.pairNumbers.size =
        ((holoCoordinates directData).gram 192).dimension := by
  apply holo_shape_of_queries directData 192 2 14
    holo_representative_code192 (by decide)
  · rw [holo_signs_code192]
    decide
  · rw [holo_numbers_code192]
    decide
  · exact holo_gram_dimension002

def mixedNumbers192 : Array Nat := #[15, 213, 1295, 1771, 2247, 2723, 3403, 4083, 147, 81, 807, 1493, 1969, 2445, 2921, 3601, 4281, 1005, 939, 873, 543, 741, 675, 609, 279, 477, 411, 345]
def mixedSigns192 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code192 :
    (directData.mixedMaps[192]!.representative,
      directData.mixedMaps[192]!.pairNumbers,
      directData.mixedMaps[192]!.signs) =
        (2,mixedNumbers192,mixedSigns192) := by
  exact projection_of_list_query directData.mixedMaps 192
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers192,mixedSigns192) (by decide +kernel)

theorem mixed_representative_code192 : directData.mixedMaps[192]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers192 mixedSigns192 mixed_map_data_code192

theorem mixed_numbers_code192 : directData.mixedMaps[192]!.pairNumbers = mixedNumbers192 :=
  map_numbers_of_tuple _ 2 mixedNumbers192 mixedSigns192 mixed_map_data_code192

theorem mixed_signs_code192 : directData.mixedMaps[192]!.signs = mixedSigns192 :=
  map_signs_of_tuple _ 2 mixedNumbers192 mixedSigns192 mixed_map_data_code192

theorem mixed_dimension_code192 :
    ((mixedCoordinates directData).gram 192).dimension = 28 :=
  mixed_dimension_of_queries directData 192 2 28
    mixed_representative_code192 mixed_gram_dimension002

theorem mixed_shape_code192 :
    directData.mixedMaps[192]!.representative < 5 ∧
      directData.mixedMaps[192]!.signs.size = directData.mixedMaps[192]!.pairNumbers.size ∧
      directData.mixedMaps[192]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 192).dimension := by
  apply mixed_shape_of_queries directData 192 2 28
    mixed_representative_code192 (by decide)
  · rw [mixed_signs_code192]
    decide
  · rw [mixed_numbers_code192]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers193 : Array Nat := #[238, 766, 922, 871, 819, 712, 483, 2138, 2180]
def holoSigns193 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code193 :
    (directData.holoMaps[193]!.representative,
      directData.holoMaps[193]!.pairNumbers,
      directData.holoMaps[193]!.signs) =
        (3,holoNumbers193,holoSigns193) := by
  exact projection_of_list_query directData.holoMaps 193
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers193,holoSigns193) (by decide +kernel)

theorem holo_representative_code193 : directData.holoMaps[193]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers193 holoSigns193 holo_map_data_code193

theorem holo_numbers_code193 : directData.holoMaps[193]!.pairNumbers = holoNumbers193 :=
  map_numbers_of_tuple _ 3 holoNumbers193 holoSigns193 holo_map_data_code193

theorem holo_signs_code193 : directData.holoMaps[193]!.signs = holoSigns193 :=
  map_signs_of_tuple _ 3 holoNumbers193 holoSigns193 holo_map_data_code193

theorem holo_dimension_code193 :
    ((holoCoordinates directData).gram 193).dimension = 9 :=
  holo_dimension_of_queries directData 193 3 9
    holo_representative_code193 holo_gram_dimension003

theorem holo_shape_code193 :
    directData.holoMaps[193]!.representative < 5 ∧
      directData.holoMaps[193]!.signs.size = directData.holoMaps[193]!.pairNumbers.size ∧
      directData.holoMaps[193]!.pairNumbers.size =
        ((holoCoordinates directData).gram 193).dimension := by
  apply holo_shape_of_queries directData 193 3 9
    holo_representative_code193 (by decide)
  · rw [holo_signs_code193]
    decide
  · rw [holo_numbers_code193]
    decide
  · exact holo_gram_dimension003

def mixedNumbers193 : Array Nat := #[244, 844, 1042, 976, 910, 778, 511, 2494, 2692, 2626, 2560, 2884, 2821, 2758, 3413, 3611, 4073, 4271]
def mixedSigns193 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code193 :
    (directData.mixedMaps[193]!.representative,
      directData.mixedMaps[193]!.pairNumbers,
      directData.mixedMaps[193]!.signs) =
        (3,mixedNumbers193,mixedSigns193) := by
  exact projection_of_list_query directData.mixedMaps 193
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers193,mixedSigns193) (by decide +kernel)

theorem mixed_representative_code193 : directData.mixedMaps[193]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers193 mixedSigns193 mixed_map_data_code193

theorem mixed_numbers_code193 : directData.mixedMaps[193]!.pairNumbers = mixedNumbers193 :=
  map_numbers_of_tuple _ 3 mixedNumbers193 mixedSigns193 mixed_map_data_code193

theorem mixed_signs_code193 : directData.mixedMaps[193]!.signs = mixedSigns193 :=
  map_signs_of_tuple _ 3 mixedNumbers193 mixedSigns193 mixed_map_data_code193

theorem mixed_dimension_code193 :
    ((mixedCoordinates directData).gram 193).dimension = 18 :=
  mixed_dimension_of_queries directData 193 3 18
    mixed_representative_code193 mixed_gram_dimension003

theorem mixed_shape_code193 :
    directData.mixedMaps[193]!.representative < 5 ∧
      directData.mixedMaps[193]!.signs.size = directData.mixedMaps[193]!.pairNumbers.size ∧
      directData.mixedMaps[193]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 193).dimension := by
  apply mixed_shape_of_queries directData 193 3 18
    mixed_representative_code193 (by decide)
  · rw [mixed_signs_code193]
    decide
  · rw [mixed_numbers_code193]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers194 : Array Nat := #[217, 745, 901, 850, 798, 691, 462, 1427, 1541]
def holoSigns194 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code194 :
    (directData.holoMaps[194]!.representative,
      directData.holoMaps[194]!.pairNumbers,
      directData.holoMaps[194]!.signs) =
        (3,holoNumbers194,holoSigns194) := by
  exact projection_of_list_query directData.holoMaps 194
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers194,holoSigns194) (by decide +kernel)

theorem holo_representative_code194 : directData.holoMaps[194]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers194 holoSigns194 holo_map_data_code194

theorem holo_numbers_code194 : directData.holoMaps[194]!.pairNumbers = holoNumbers194 :=
  map_numbers_of_tuple _ 3 holoNumbers194 holoSigns194 holo_map_data_code194

theorem holo_signs_code194 : directData.holoMaps[194]!.signs = holoSigns194 :=
  map_signs_of_tuple _ 3 holoNumbers194 holoSigns194 holo_map_data_code194

theorem holo_dimension_code194 :
    ((holoCoordinates directData).gram 194).dimension = 9 :=
  holo_dimension_of_queries directData 194 3 9
    holo_representative_code194 holo_gram_dimension003

theorem holo_shape_code194 :
    directData.holoMaps[194]!.representative < 5 ∧
      directData.holoMaps[194]!.signs.size = directData.holoMaps[194]!.pairNumbers.size ∧
      directData.holoMaps[194]!.pairNumbers.size =
        ((holoCoordinates directData).gram 194).dimension := by
  apply holo_shape_of_queries directData 194 3 9
    holo_representative_code194 (by decide)
  · rw [holo_signs_code194]
    decide
  · rw [holo_numbers_code194]
    decide
  · exact holo_gram_dimension003

def mixedNumbers194 : Array Nat := #[223, 823, 1021, 955, 889, 757, 490, 1087, 1285, 1219, 1153, 1477, 1414, 1351, 1778, 1976, 2240, 2438]
def mixedSigns194 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code194 :
    (directData.mixedMaps[194]!.representative,
      directData.mixedMaps[194]!.pairNumbers,
      directData.mixedMaps[194]!.signs) =
        (3,mixedNumbers194,mixedSigns194) := by
  exact projection_of_list_query directData.mixedMaps 194
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers194,mixedSigns194) (by decide +kernel)

theorem mixed_representative_code194 : directData.mixedMaps[194]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers194 mixedSigns194 mixed_map_data_code194

theorem mixed_numbers_code194 : directData.mixedMaps[194]!.pairNumbers = mixedNumbers194 :=
  map_numbers_of_tuple _ 3 mixedNumbers194 mixedSigns194 mixed_map_data_code194

theorem mixed_signs_code194 : directData.mixedMaps[194]!.signs = mixedSigns194 :=
  map_signs_of_tuple _ 3 mixedNumbers194 mixedSigns194 mixed_map_data_code194

theorem mixed_dimension_code194 :
    ((mixedCoordinates directData).gram 194).dimension = 18 :=
  mixed_dimension_of_queries directData 194 3 18
    mixed_representative_code194 mixed_gram_dimension003

theorem mixed_shape_code194 :
    directData.mixedMaps[194]!.representative < 5 ∧
      directData.mixedMaps[194]!.signs.size = directData.mixedMaps[194]!.pairNumbers.size ∧
      directData.mixedMaps[194]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 194).dimension := by
  apply mixed_shape_of_queries directData 194 3 18
    mixed_representative_code194 (by decide)
  · rw [mixed_signs_code194]
    decide
  · rw [mixed_numbers_code194]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers195 : Array Nat := #[929, 1126, 1261]
def holoSigns195 : Array Int := #[1, 1, 1]

theorem holo_map_data_code195 :
    (directData.holoMaps[195]!.representative,
      directData.holoMaps[195]!.pairNumbers,
      directData.holoMaps[195]!.signs) =
        (4,holoNumbers195,holoSigns195) := by
  exact projection_of_list_query directData.holoMaps 195
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers195,holoSigns195) (by decide +kernel)

theorem holo_representative_code195 : directData.holoMaps[195]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers195 holoSigns195 holo_map_data_code195

theorem holo_numbers_code195 : directData.holoMaps[195]!.pairNumbers = holoNumbers195 :=
  map_numbers_of_tuple _ 4 holoNumbers195 holoSigns195 holo_map_data_code195

theorem holo_signs_code195 : directData.holoMaps[195]!.signs = holoSigns195 :=
  map_signs_of_tuple _ 4 holoNumbers195 holoSigns195 holo_map_data_code195

theorem holo_dimension_code195 :
    ((holoCoordinates directData).gram 195).dimension = 3 :=
  holo_dimension_of_queries directData 195 4 3
    holo_representative_code195 holo_gram_dimension004

theorem holo_shape_code195 :
    directData.holoMaps[195]!.representative < 5 ∧
      directData.holoMaps[195]!.signs.size = directData.holoMaps[195]!.pairNumbers.size ∧
      directData.holoMaps[195]!.pairNumbers.size =
        ((holoCoordinates directData).gram 195).dimension := by
  apply holo_shape_of_queries directData 195 4 3
    holo_representative_code195 (by decide)
  · rw [holo_signs_code195]
    decide
  · rw [holo_numbers_code195]
    decide
  · exact holo_gram_dimension004

def mixedNumbers195 : Array Nat := #[1049, 1316, 1514, 2702, 2900, 2963]
def mixedSigns195 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code195 :
    (directData.mixedMaps[195]!.representative,
      directData.mixedMaps[195]!.pairNumbers,
      directData.mixedMaps[195]!.signs) =
        (4,mixedNumbers195,mixedSigns195) := by
  exact projection_of_list_query directData.mixedMaps 195
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers195,mixedSigns195) (by decide +kernel)

theorem mixed_representative_code195 : directData.mixedMaps[195]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers195 mixedSigns195 mixed_map_data_code195

theorem mixed_numbers_code195 : directData.mixedMaps[195]!.pairNumbers = mixedNumbers195 :=
  map_numbers_of_tuple _ 4 mixedNumbers195 mixedSigns195 mixed_map_data_code195

theorem mixed_signs_code195 : directData.mixedMaps[195]!.signs = mixedSigns195 :=
  map_signs_of_tuple _ 4 mixedNumbers195 mixedSigns195 mixed_map_data_code195

theorem mixed_dimension_code195 :
    ((mixedCoordinates directData).gram 195).dimension = 6 :=
  mixed_dimension_of_queries directData 195 4 6
    mixed_representative_code195 mixed_gram_dimension004

theorem mixed_shape_code195 :
    directData.mixedMaps[195]!.representative < 5 ∧
      directData.mixedMaps[195]!.signs.size = directData.mixedMaps[195]!.pairNumbers.size ∧
      directData.mixedMaps[195]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 195).dimension := by
  apply mixed_shape_of_queries directData 195 4 6
    mixed_representative_code195 (by decide)
  · rw [mixed_signs_code195]
    decide
  · rw [mixed_numbers_code195]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers196 : Array Nat := #[11, 203, 1104, 1419, 1685, 1902, 2127, 2252, 140, 76, 273, 453, 394, 334]
def holoSigns196 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code196 :
    (directData.holoMaps[196]!.representative,
      directData.holoMaps[196]!.pairNumbers,
      directData.holoMaps[196]!.signs) =
        (2,holoNumbers196,holoSigns196) := by
  exact projection_of_list_query directData.holoMaps 196
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers196,holoSigns196) (by decide +kernel)

theorem holo_representative_code196 : directData.holoMaps[196]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers196 holoSigns196 holo_map_data_code196

theorem holo_numbers_code196 : directData.holoMaps[196]!.pairNumbers = holoNumbers196 :=
  map_numbers_of_tuple _ 2 holoNumbers196 holoSigns196 holo_map_data_code196

theorem holo_signs_code196 : directData.holoMaps[196]!.signs = holoSigns196 :=
  map_signs_of_tuple _ 2 holoNumbers196 holoSigns196 holo_map_data_code196

theorem holo_dimension_code196 :
    ((holoCoordinates directData).gram 196).dimension = 14 :=
  holo_dimension_of_queries directData 196 2 14
    holo_representative_code196 holo_gram_dimension002

theorem holo_shape_code196 :
    directData.holoMaps[196]!.representative < 5 ∧
      directData.holoMaps[196]!.signs.size = directData.holoMaps[196]!.pairNumbers.size ∧
      directData.holoMaps[196]!.pairNumbers.size =
        ((holoCoordinates directData).gram 196).dimension := by
  apply holo_shape_of_queries directData 196 2 14
    holo_representative_code196 (by decide)
  · rw [holo_signs_code196]
    decide
  · rw [holo_numbers_code196]
    decide
  · exact holo_gram_dimension002

def mixedNumbers196 : Array Nat := #[11, 209, 1294, 1770, 2246, 2722, 3402, 4082, 143, 77, 539, 1426, 1902, 2378, 2854, 3534, 4214, 737, 671, 605, 283, 481, 415, 349, 811, 1009, 943, 877]
def mixedSigns196 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code196 :
    (directData.mixedMaps[196]!.representative,
      directData.mixedMaps[196]!.pairNumbers,
      directData.mixedMaps[196]!.signs) =
        (2,mixedNumbers196,mixedSigns196) := by
  exact projection_of_list_query directData.mixedMaps 196
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers196,mixedSigns196) (by decide +kernel)

theorem mixed_representative_code196 : directData.mixedMaps[196]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers196 mixedSigns196 mixed_map_data_code196

theorem mixed_numbers_code196 : directData.mixedMaps[196]!.pairNumbers = mixedNumbers196 :=
  map_numbers_of_tuple _ 2 mixedNumbers196 mixedSigns196 mixed_map_data_code196

theorem mixed_signs_code196 : directData.mixedMaps[196]!.signs = mixedSigns196 :=
  map_signs_of_tuple _ 2 mixedNumbers196 mixedSigns196 mixed_map_data_code196

theorem mixed_dimension_code196 :
    ((mixedCoordinates directData).gram 196).dimension = 28 :=
  mixed_dimension_of_queries directData 196 2 28
    mixed_representative_code196 mixed_gram_dimension002

theorem mixed_shape_code196 :
    directData.mixedMaps[196]!.representative < 5 ∧
      directData.mixedMaps[196]!.signs.size = directData.mixedMaps[196]!.pairNumbers.size ∧
      directData.mixedMaps[196]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 196).dimension := by
  apply mixed_shape_of_queries directData 196 2 28
    mixed_representative_code196 (by decide)
  · rw [mixed_signs_code196]
    decide
  · rw [mixed_numbers_code196]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers197 : Array Nat := #[237, 540, 708, 653, 597, 484, 926, 2137, 2166]
def holoSigns197 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code197 :
    (directData.holoMaps[197]!.representative,
      directData.holoMaps[197]!.pairNumbers,
      directData.holoMaps[197]!.signs) =
        (3,holoNumbers197,holoSigns197) := by
  exact projection_of_list_query directData.holoMaps 197
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers197,holoSigns197) (by decide +kernel)

theorem holo_representative_code197 : directData.holoMaps[197]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers197 holoSigns197 holo_map_data_code197

theorem holo_numbers_code197 : directData.holoMaps[197]!.pairNumbers = holoNumbers197 :=
  map_numbers_of_tuple _ 3 holoNumbers197 holoSigns197 holo_map_data_code197

theorem holo_signs_code197 : directData.holoMaps[197]!.signs = holoSigns197 :=
  map_signs_of_tuple _ 3 holoNumbers197 holoSigns197 holo_map_data_code197

theorem holo_dimension_code197 :
    ((holoCoordinates directData).gram 197).dimension = 9 :=
  holo_dimension_of_queries directData 197 3 9
    holo_representative_code197 holo_gram_dimension003

theorem holo_shape_code197 :
    directData.holoMaps[197]!.representative < 5 ∧
      directData.holoMaps[197]!.signs.size = directData.holoMaps[197]!.pairNumbers.size ∧
      directData.holoMaps[197]!.pairNumbers.size =
        ((holoCoordinates directData).gram 197).dimension := by
  apply holo_shape_of_queries directData 197 3 9
    holo_representative_code197 (by decide)
  · rw [holo_signs_code197]
    decide
  · rw [holo_numbers_code197]
    decide
  · exact holo_gram_dimension003

def mixedNumbers197 : Array Nat := #[243, 576, 774, 708, 642, 512, 1046, 2490, 2688, 2622, 2556, 2817, 2762, 2888, 3412, 3544, 4072, 4204]
def mixedSigns197 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code197 :
    (directData.mixedMaps[197]!.representative,
      directData.mixedMaps[197]!.pairNumbers,
      directData.mixedMaps[197]!.signs) =
        (3,mixedNumbers197,mixedSigns197) := by
  exact projection_of_list_query directData.mixedMaps 197
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers197,mixedSigns197) (by decide +kernel)

theorem mixed_representative_code197 : directData.mixedMaps[197]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers197 mixedSigns197 mixed_map_data_code197

theorem mixed_numbers_code197 : directData.mixedMaps[197]!.pairNumbers = mixedNumbers197 :=
  map_numbers_of_tuple _ 3 mixedNumbers197 mixedSigns197 mixed_map_data_code197

theorem mixed_signs_code197 : directData.mixedMaps[197]!.signs = mixedSigns197 :=
  map_signs_of_tuple _ 3 mixedNumbers197 mixedSigns197 mixed_map_data_code197

theorem mixed_dimension_code197 :
    ((mixedCoordinates directData).gram 197).dimension = 18 :=
  mixed_dimension_of_queries directData 197 3 18
    mixed_representative_code197 mixed_gram_dimension003

theorem mixed_shape_code197 :
    directData.mixedMaps[197]!.representative < 5 ∧
      directData.mixedMaps[197]!.signs.size = directData.mixedMaps[197]!.pairNumbers.size ∧
      directData.mixedMaps[197]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 197).dimension := by
  apply mixed_shape_of_queries directData 197 3 18
    mixed_representative_code197 (by decide)
  · rw [mixed_signs_code197]
    decide
  · rw [mixed_numbers_code197]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers198 : Array Nat := #[216, 519, 687, 632, 576, 463, 905, 1426, 1503]
def holoSigns198 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code198 :
    (directData.holoMaps[198]!.representative,
      directData.holoMaps[198]!.pairNumbers,
      directData.holoMaps[198]!.signs) =
        (3,holoNumbers198,holoSigns198) := by
  exact projection_of_list_query directData.holoMaps 198
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers198,holoSigns198) (by decide +kernel)

theorem holo_representative_code198 : directData.holoMaps[198]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers198 holoSigns198 holo_map_data_code198

theorem holo_numbers_code198 : directData.holoMaps[198]!.pairNumbers = holoNumbers198 :=
  map_numbers_of_tuple _ 3 holoNumbers198 holoSigns198 holo_map_data_code198

theorem holo_signs_code198 : directData.holoMaps[198]!.signs = holoSigns198 :=
  map_signs_of_tuple _ 3 holoNumbers198 holoSigns198 holo_map_data_code198

theorem holo_dimension_code198 :
    ((holoCoordinates directData).gram 198).dimension = 9 :=
  holo_dimension_of_queries directData 198 3 9
    holo_representative_code198 holo_gram_dimension003

theorem holo_shape_code198 :
    directData.holoMaps[198]!.representative < 5 ∧
      directData.holoMaps[198]!.signs.size = directData.holoMaps[198]!.pairNumbers.size ∧
      directData.holoMaps[198]!.pairNumbers.size =
        ((holoCoordinates directData).gram 198).dimension := by
  apply holo_shape_of_queries directData 198 3 9
    holo_representative_code198 (by decide)
  · rw [holo_signs_code198]
    decide
  · rw [holo_numbers_code198]
    decide
  · exact holo_gram_dimension003

def mixedNumbers198 : Array Nat := #[222, 555, 753, 687, 621, 491, 1025, 1083, 1281, 1215, 1149, 1410, 1355, 1481, 1777, 1909, 2239, 2371]
def mixedSigns198 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code198 :
    (directData.mixedMaps[198]!.representative,
      directData.mixedMaps[198]!.pairNumbers,
      directData.mixedMaps[198]!.signs) =
        (3,mixedNumbers198,mixedSigns198) := by
  exact projection_of_list_query directData.mixedMaps 198
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers198,mixedSigns198) (by decide +kernel)

theorem mixed_representative_code198 : directData.mixedMaps[198]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers198 mixedSigns198 mixed_map_data_code198

theorem mixed_numbers_code198 : directData.mixedMaps[198]!.pairNumbers = mixedNumbers198 :=
  map_numbers_of_tuple _ 3 mixedNumbers198 mixedSigns198 mixed_map_data_code198

theorem mixed_signs_code198 : directData.mixedMaps[198]!.signs = mixedSigns198 :=
  map_signs_of_tuple _ 3 mixedNumbers198 mixedSigns198 mixed_map_data_code198

theorem mixed_dimension_code198 :
    ((mixedCoordinates directData).gram 198).dimension = 18 :=
  mixed_dimension_of_queries directData 198 3 18
    mixed_representative_code198 mixed_gram_dimension003

theorem mixed_shape_code198 :
    directData.mixedMaps[198]!.representative < 5 ∧
      directData.mixedMaps[198]!.signs.size = directData.mixedMaps[198]!.pairNumbers.size ∧
      directData.mixedMaps[198]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 198).dimension := by
  apply mixed_shape_of_queries directData 198 3 18
    mixed_representative_code198 (by decide)
  · rw [mixed_signs_code198]
    decide
  · rw [mixed_numbers_code198]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers199 : Array Nat := #[715, 1125, 1216]
def holoSigns199 : Array Int := #[1, 1, 1]

theorem holo_map_data_code199 :
    (directData.holoMaps[199]!.representative,
      directData.holoMaps[199]!.pairNumbers,
      directData.holoMaps[199]!.signs) =
        (4,holoNumbers199,holoSigns199) := by
  exact projection_of_list_query directData.holoMaps 199
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers199,holoSigns199) (by decide +kernel)

theorem holo_representative_code199 : directData.holoMaps[199]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers199 holoSigns199 holo_map_data_code199

theorem holo_numbers_code199 : directData.holoMaps[199]!.pairNumbers = holoNumbers199 :=
  map_numbers_of_tuple _ 4 holoNumbers199 holoSigns199 holo_map_data_code199

theorem holo_signs_code199 : directData.holoMaps[199]!.signs = holoSigns199 :=
  map_signs_of_tuple _ 4 holoNumbers199 holoSigns199 holo_map_data_code199

theorem holo_dimension_code199 :
    ((holoCoordinates directData).gram 199).dimension = 3 :=
  holo_dimension_of_queries directData 199 4 3
    holo_representative_code199 holo_gram_dimension004

theorem holo_shape_code199 :
    directData.holoMaps[199]!.representative < 5 ∧
      directData.holoMaps[199]!.signs.size = directData.holoMaps[199]!.pairNumbers.size ∧
      directData.holoMaps[199]!.pairNumbers.size =
        ((holoCoordinates directData).gram 199).dimension := by
  apply holo_shape_of_queries directData 199 4 3
    holo_representative_code199 (by decide)
  · rw [holo_signs_code199]
    decide
  · rw [holo_numbers_code199]
    decide
  · exact holo_gram_dimension004

def mixedNumbers199 : Array Nat := #[781, 1315, 1447, 2701, 2833, 2959]
def mixedSigns199 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code199 :
    (directData.mixedMaps[199]!.representative,
      directData.mixedMaps[199]!.pairNumbers,
      directData.mixedMaps[199]!.signs) =
        (4,mixedNumbers199,mixedSigns199) := by
  exact projection_of_list_query directData.mixedMaps 199
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers199,mixedSigns199) (by decide +kernel)

theorem mixed_representative_code199 : directData.mixedMaps[199]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers199 mixedSigns199 mixed_map_data_code199

theorem mixed_numbers_code199 : directData.mixedMaps[199]!.pairNumbers = mixedNumbers199 :=
  map_numbers_of_tuple _ 4 mixedNumbers199 mixedSigns199 mixed_map_data_code199

theorem mixed_signs_code199 : directData.mixedMaps[199]!.signs = mixedSigns199 :=
  map_signs_of_tuple _ 4 mixedNumbers199 mixedSigns199 mixed_map_data_code199

theorem mixed_dimension_code199 :
    ((mixedCoordinates directData).gram 199).dimension = 6 :=
  mixed_dimension_of_queries directData 199 4 6
    mixed_representative_code199 mixed_gram_dimension004

theorem mixed_shape_code199 :
    directData.mixedMaps[199]!.representative < 5 ∧
      directData.mixedMaps[199]!.signs.size = directData.mixedMaps[199]!.pairNumbers.size ∧
      directData.mixedMaps[199]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 199).dimension := by
  apply mixed_shape_of_queries directData 199 4 6
    mixed_representative_code199 (by decide)
  · rw [mixed_signs_code199]
    decide
  · rw [mixed_numbers_code199]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers200 : Array Nat := #[14, 143, 1057, 1379, 1652, 1876, 2111, 2246, 81, 208, 389, 268, 450, 331]
def holoSigns200 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code200 :
    (directData.holoMaps[200]!.representative,
      directData.holoMaps[200]!.pairNumbers,
      directData.holoMaps[200]!.signs) =
        (2,holoNumbers200,holoSigns200) := by
  exact projection_of_list_query directData.holoMaps 200
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers200,holoSigns200) (by decide +kernel)

theorem holo_representative_code200 : directData.holoMaps[200]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers200 holoSigns200 holo_map_data_code200

theorem holo_numbers_code200 : directData.holoMaps[200]!.pairNumbers = holoNumbers200 :=
  map_numbers_of_tuple _ 2 holoNumbers200 holoSigns200 holo_map_data_code200

theorem holo_signs_code200 : directData.holoMaps[200]!.signs = holoSigns200 :=
  map_signs_of_tuple _ 2 holoNumbers200 holoSigns200 holo_map_data_code200

theorem holo_dimension_code200 :
    ((holoCoordinates directData).gram 200).dimension = 14 :=
  holo_dimension_of_queries directData 200 2 14
    holo_representative_code200 holo_gram_dimension002

theorem holo_shape_code200 :
    directData.holoMaps[200]!.representative < 5 ∧
      directData.holoMaps[200]!.signs.size = directData.holoMaps[200]!.pairNumbers.size ∧
      directData.holoMaps[200]!.pairNumbers.size =
        ((holoCoordinates directData).gram 200).dimension := by
  apply holo_shape_of_queries directData 200 2 14
    holo_representative_code200 (by decide)
  · rw [holo_signs_code200]
    decide
  · rw [holo_numbers_code200]
    decide
  · exact holo_gram_dimension002

def mixedNumbers200 : Array Nat := #[14, 146, 1228, 1704, 2180, 2656, 3336, 4016, 82, 214, 806, 1492, 1968, 2444, 2920, 3600, 4280, 938, 874, 1006, 542, 674, 610, 742, 278, 410, 346, 478]
def mixedSigns200 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, 1]

theorem mixed_map_data_code200 :
    (directData.mixedMaps[200]!.representative,
      directData.mixedMaps[200]!.pairNumbers,
      directData.mixedMaps[200]!.signs) =
        (2,mixedNumbers200,mixedSigns200) := by
  exact projection_of_list_query directData.mixedMaps 200
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers200,mixedSigns200) (by decide +kernel)

theorem mixed_representative_code200 : directData.mixedMaps[200]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers200 mixedSigns200 mixed_map_data_code200

theorem mixed_numbers_code200 : directData.mixedMaps[200]!.pairNumbers = mixedNumbers200 :=
  map_numbers_of_tuple _ 2 mixedNumbers200 mixedSigns200 mixed_map_data_code200

theorem mixed_signs_code200 : directData.mixedMaps[200]!.signs = mixedSigns200 :=
  map_signs_of_tuple _ 2 mixedNumbers200 mixedSigns200 mixed_map_data_code200

theorem mixed_dimension_code200 :
    ((mixedCoordinates directData).gram 200).dimension = 28 :=
  mixed_dimension_of_queries directData 200 2 28
    mixed_representative_code200 mixed_gram_dimension002

theorem mixed_shape_code200 :
    directData.mixedMaps[200]!.representative < 5 ∧
      directData.mixedMaps[200]!.signs.size = directData.mixedMaps[200]!.pairNumbers.size ∧
      directData.mixedMaps[200]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 200).dimension := by
  apply mixed_shape_of_queries directData 200 2 28
    mixed_representative_code200 (by decide)
  · rw [mixed_signs_code200]
    decide
  · rw [mixed_numbers_code200]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers201 : Array Nat := #[174, 765, 870, 820, 923, 656, 423, 2121, 2179]
def holoSigns201 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1]

theorem holo_map_data_code201 :
    (directData.holoMaps[201]!.representative,
      directData.holoMaps[201]!.pairNumbers,
      directData.holoMaps[201]!.signs) =
        (3,holoNumbers201,holoSigns201) := by
  exact projection_of_list_query directData.holoMaps 201
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers201,holoSigns201) (by decide +kernel)

theorem holo_representative_code201 : directData.holoMaps[201]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers201 holoSigns201 holo_map_data_code201

theorem holo_numbers_code201 : directData.holoMaps[201]!.pairNumbers = holoNumbers201 :=
  map_numbers_of_tuple _ 3 holoNumbers201 holoSigns201 holo_map_data_code201

theorem holo_signs_code201 : directData.holoMaps[201]!.signs = holoSigns201 :=
  map_signs_of_tuple _ 3 holoNumbers201 holoSigns201 holo_map_data_code201

theorem holo_dimension_code201 :
    ((holoCoordinates directData).gram 201).dimension = 9 :=
  holo_dimension_of_queries directData 201 3 9
    holo_representative_code201 holo_gram_dimension003

theorem holo_shape_code201 :
    directData.holoMaps[201]!.representative < 5 ∧
      directData.holoMaps[201]!.signs.size = directData.holoMaps[201]!.pairNumbers.size ∧
      directData.holoMaps[201]!.pairNumbers.size =
        ((holoCoordinates directData).gram 201).dimension := by
  apply holo_shape_of_queries directData 201 3 9
    holo_representative_code201 (by decide)
  · rw [holo_signs_code201]
    decide
  · rw [holo_numbers_code201]
    decide
  · exact holo_gram_dimension003

def mixedNumbers201 : Array Nat := #[177, 843, 975, 911, 1043, 711, 444, 2493, 2625, 2561, 2693, 2883, 2820, 2757, 3346, 3610, 4006, 4270]
def mixedSigns201 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code201 :
    (directData.mixedMaps[201]!.representative,
      directData.mixedMaps[201]!.pairNumbers,
      directData.mixedMaps[201]!.signs) =
        (3,mixedNumbers201,mixedSigns201) := by
  exact projection_of_list_query directData.mixedMaps 201
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers201,mixedSigns201) (by decide +kernel)

theorem mixed_representative_code201 : directData.mixedMaps[201]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers201 mixedSigns201 mixed_map_data_code201

theorem mixed_numbers_code201 : directData.mixedMaps[201]!.pairNumbers = mixedNumbers201 :=
  map_numbers_of_tuple _ 3 mixedNumbers201 mixedSigns201 mixed_map_data_code201

theorem mixed_signs_code201 : directData.mixedMaps[201]!.signs = mixedSigns201 :=
  map_signs_of_tuple _ 3 mixedNumbers201 mixedSigns201 mixed_map_data_code201

theorem mixed_dimension_code201 :
    ((mixedCoordinates directData).gram 201).dimension = 18 :=
  mixed_dimension_of_queries directData 201 3 18
    mixed_representative_code201 mixed_gram_dimension003

theorem mixed_shape_code201 :
    directData.mixedMaps[201]!.representative < 5 ∧
      directData.mixedMaps[201]!.signs.size = directData.mixedMaps[201]!.pairNumbers.size ∧
      directData.mixedMaps[201]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 201).dimension := by
  apply mixed_shape_of_queries directData 201 3 18
    mixed_representative_code201 (by decide)
  · rw [mixed_signs_code201]
    decide
  · rw [mixed_numbers_code201]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes192Data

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
