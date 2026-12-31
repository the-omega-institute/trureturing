/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032Data/FactsPart00.holo_map_data_code032
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers032 : Array Nat := #[30, 97, 163, 228, 292, 535, 762, 1822, 2077, 2232, 959, 1010, 1060, 1109, 1157, 1204, 1250, 2003, 2188, 2273]
def holoSigns032 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code032 :
    (directData.holoMaps[32]!.representative,
      directData.holoMaps[32]!.pairNumbers,
      directData.holoMaps[32]!.signs) =
        (1,holoNumbers032,holoSigns032) := by
  exact projection_of_list_query directData.holoMaps 32
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers032,holoSigns032) (by decide +kernel)

theorem holo_representative_code032 : directData.holoMaps[32]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers032 holoSigns032 holo_map_data_code032

theorem holo_numbers_code032 : directData.holoMaps[32]!.pairNumbers = holoNumbers032 :=
  map_numbers_of_tuple _ 1 holoNumbers032 holoSigns032 holo_map_data_code032

theorem holo_signs_code032 : directData.holoMaps[32]!.signs = holoSigns032 :=
  map_signs_of_tuple _ 1 holoNumbers032 holoSigns032 holo_map_data_code032

theorem holo_dimension_code032 :
    ((holoCoordinates directData).gram 32).dimension = 20 :=
  holo_dimension_of_queries directData 32 1 20
    holo_representative_code032 holo_gram_dimension001

theorem holo_shape_code032 :
    directData.holoMaps[32]!.representative < 5 ∧
      directData.holoMaps[32]!.signs.size = directData.holoMaps[32]!.pairNumbers.size ∧
      directData.holoMaps[32]!.pairNumbers.size =
        ((holoCoordinates directData).gram 32).dimension := by
  apply holo_shape_of_queries directData 32 1 20
    holo_representative_code032 (by decide)
  · rw [holo_signs_code032]
    decide
  · rw [holo_numbers_code032]
    decide
  · exact holo_gram_dimension001

def mixedNumbers032 : Array Nat := #[30, 98, 166, 234, 302, 571, 840, 2525, 3205, 3885, 2010, 2078, 2146, 2214, 2282, 2353, 2424, 3119, 3799, 4479, 1557, 1625, 1693, 1761, 1829, 1897, 1965, 3059, 3739, 4419, 1095, 1163, 1231, 1299, 1367, 1435, 1503, 2993, 3673, 4353]
def mixedSigns032 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code032 :
    (directData.mixedMaps[32]!.representative,
      directData.mixedMaps[32]!.pairNumbers,
      directData.mixedMaps[32]!.signs) =
        (1,mixedNumbers032,mixedSigns032) := by
  exact projection_of_list_query directData.mixedMaps 32
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers032,mixedSigns032) (by decide +kernel)

theorem mixed_representative_code032 : directData.mixedMaps[32]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers032 mixedSigns032 mixed_map_data_code032

theorem mixed_numbers_code032 : directData.mixedMaps[32]!.pairNumbers = mixedNumbers032 :=
  map_numbers_of_tuple _ 1 mixedNumbers032 mixedSigns032 mixed_map_data_code032

theorem mixed_signs_code032 : directData.mixedMaps[32]!.signs = mixedSigns032 :=
  map_signs_of_tuple _ 1 mixedNumbers032 mixedSigns032 mixed_map_data_code032

theorem mixed_dimension_code032 :
    ((mixedCoordinates directData).gram 32).dimension = 40 :=
  mixed_dimension_of_queries directData 32 1 40
    mixed_representative_code032 mixed_gram_dimension001

theorem mixed_shape_code032 :
    directData.mixedMaps[32]!.representative < 5 ∧
      directData.mixedMaps[32]!.signs.size = directData.mixedMaps[32]!.pairNumbers.size ∧
      directData.mixedMaps[32]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 32).dimension := by
  apply mixed_shape_of_queries directData 32 1 40
    mixed_representative_code032 (by decide)
  · rw [mixed_signs_code032]
    decide
  · rw [mixed_numbers_code032]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers033 : Array Nat := #[46, 1582, 1619, 1655, 1690, 1724, 1757, 1789, 1309, 981, 2087, 2213, 2209, 2198]
def holoSigns033 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code033 :
    (directData.holoMaps[33]!.representative,
      directData.holoMaps[33]!.pairNumbers,
      directData.holoMaps[33]!.signs) =
        (2,holoNumbers033,holoSigns033) := by
  exact projection_of_list_query directData.holoMaps 33
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers033,holoSigns033) (by decide +kernel)

theorem holo_representative_code033 : directData.holoMaps[33]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers033 holoSigns033 holo_map_data_code033

theorem holo_numbers_code033 : directData.holoMaps[33]!.pairNumbers = holoNumbers033 :=
  map_numbers_of_tuple _ 2 holoNumbers033 holoSigns033 holo_map_data_code033

theorem holo_signs_code033 : directData.holoMaps[33]!.signs = holoSigns033 :=
  map_signs_of_tuple _ 2 holoNumbers033 holoSigns033 holo_map_data_code033

theorem holo_dimension_code033 :
    ((holoCoordinates directData).gram 33).dimension = 14 :=
  holo_dimension_of_queries directData 33 2 14
    holo_representative_code033 holo_gram_dimension002

theorem holo_shape_code033 :
    directData.holoMaps[33]!.representative < 5 ∧
      directData.holoMaps[33]!.signs.size = directData.holoMaps[33]!.pairNumbers.size ∧
      directData.holoMaps[33]!.pairNumbers.size =
        ((holoCoordinates directData).gram 33).dimension := by
  apply holo_shape_of_queries directData 33 2 14
    holo_representative_code033 (by decide)
  · rw [holo_signs_code033]
    decide
  · rw [holo_numbers_code033]
    decide
  · exact holo_gram_dimension002

def mixedNumbers033 : Array Nat := #[46, 2047, 2115, 2183, 2251, 2319, 2387, 2455, 1585, 1117, 2509, 2577, 2645, 2713, 2781, 2849, 2917, 3082, 3031, 2971, 3215, 3809, 3749, 3683, 3875, 4469, 4409, 4343]
def mixedSigns033 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code033 :
    (directData.mixedMaps[33]!.representative,
      directData.mixedMaps[33]!.pairNumbers,
      directData.mixedMaps[33]!.signs) =
        (2,mixedNumbers033,mixedSigns033) := by
  exact projection_of_list_query directData.mixedMaps 33
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers033,mixedSigns033) (by decide +kernel)

theorem mixed_representative_code033 : directData.mixedMaps[33]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers033 mixedSigns033 mixed_map_data_code033

theorem mixed_numbers_code033 : directData.mixedMaps[33]!.pairNumbers = mixedNumbers033 :=
  map_numbers_of_tuple _ 2 mixedNumbers033 mixedSigns033 mixed_map_data_code033

theorem mixed_signs_code033 : directData.mixedMaps[33]!.signs = mixedSigns033 :=
  map_signs_of_tuple _ 2 mixedNumbers033 mixedSigns033 mixed_map_data_code033

theorem mixed_dimension_code033 :
    ((mixedCoordinates directData).gram 33).dimension = 28 :=
  mixed_dimension_of_queries directData 33 2 28
    mixed_representative_code033 mixed_gram_dimension002

theorem mixed_shape_code033 :
    directData.mixedMaps[33]!.representative < 5 ∧
      directData.mixedMaps[33]!.signs.size = directData.mixedMaps[33]!.pairNumbers.size ∧
      directData.mixedMaps[33]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 33).dimension := by
  apply mixed_shape_of_queries directData 33 2 28
    mixed_representative_code033 (by decide)
  · rw [mixed_signs_code033]
    decide
  · rw [mixed_numbers_code033]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers034 : Array Nat := #[23, 90, 156, 221, 285, 528, 755, 1821, 2076, 2231, 966, 1017, 1067, 1116, 1164, 1211, 1257, 2004, 2189, 2274]
def holoSigns034 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code034 :
    (directData.holoMaps[34]!.representative,
      directData.holoMaps[34]!.pairNumbers,
      directData.holoMaps[34]!.signs) =
        (1,holoNumbers034,holoSigns034) := by
  exact projection_of_list_query directData.holoMaps 34
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,holoNumbers034,holoSigns034) (by decide +kernel)

theorem holo_representative_code034 : directData.holoMaps[34]!.representative = 1 :=
  map_representative_of_tuple _ 1 holoNumbers034 holoSigns034 holo_map_data_code034

theorem holo_numbers_code034 : directData.holoMaps[34]!.pairNumbers = holoNumbers034 :=
  map_numbers_of_tuple _ 1 holoNumbers034 holoSigns034 holo_map_data_code034

theorem holo_signs_code034 : directData.holoMaps[34]!.signs = holoSigns034 :=
  map_signs_of_tuple _ 1 holoNumbers034 holoSigns034 holo_map_data_code034

theorem holo_dimension_code034 :
    ((holoCoordinates directData).gram 34).dimension = 20 :=
  holo_dimension_of_queries directData 34 1 20
    holo_representative_code034 holo_gram_dimension001

theorem holo_shape_code034 :
    directData.holoMaps[34]!.representative < 5 ∧
      directData.holoMaps[34]!.signs.size = directData.holoMaps[34]!.pairNumbers.size ∧
      directData.holoMaps[34]!.pairNumbers.size =
        ((holoCoordinates directData).gram 34).dimension := by
  apply holo_shape_of_queries directData 34 1 20
    holo_representative_code034 (by decide)
  · rw [holo_signs_code034]
    decide
  · rw [holo_numbers_code034]
    decide
  · exact holo_gram_dimension001

def mixedNumbers034 : Array Nat := #[23, 91, 159, 227, 295, 564, 833, 2524, 3204, 3884, 1541, 1609, 1677, 1745, 1813, 1884, 1955, 3052, 3732, 4412, 1102, 1170, 1238, 1306, 1374, 1442, 1510, 2994, 3674, 4354, 2026, 2094, 2162, 2230, 2298, 2366, 2434, 3126, 3806, 4486]
def mixedSigns034 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code034 :
    (directData.mixedMaps[34]!.representative,
      directData.mixedMaps[34]!.pairNumbers,
      directData.mixedMaps[34]!.signs) =
        (1,mixedNumbers034,mixedSigns034) := by
  exact projection_of_list_query directData.mixedMaps 34
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (1,mixedNumbers034,mixedSigns034) (by decide +kernel)

theorem mixed_representative_code034 : directData.mixedMaps[34]!.representative = 1 :=
  map_representative_of_tuple _ 1 mixedNumbers034 mixedSigns034 mixed_map_data_code034

theorem mixed_numbers_code034 : directData.mixedMaps[34]!.pairNumbers = mixedNumbers034 :=
  map_numbers_of_tuple _ 1 mixedNumbers034 mixedSigns034 mixed_map_data_code034

theorem mixed_signs_code034 : directData.mixedMaps[34]!.signs = mixedSigns034 :=
  map_signs_of_tuple _ 1 mixedNumbers034 mixedSigns034 mixed_map_data_code034

theorem mixed_dimension_code034 :
    ((mixedCoordinates directData).gram 34).dimension = 40 :=
  mixed_dimension_of_queries directData 34 1 40
    mixed_representative_code034 mixed_gram_dimension001

theorem mixed_shape_code034 :
    directData.mixedMaps[34]!.representative < 5 ∧
      directData.mixedMaps[34]!.signs.size = directData.mixedMaps[34]!.pairNumbers.size ∧
      directData.mixedMaps[34]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 34).dimension := by
  apply mixed_shape_of_queries directData 34 1 40
    mixed_representative_code034 (by decide)
  · rw [mixed_signs_code034]
    decide
  · rw [mixed_numbers_code034]
    decide
  · exact mixed_gram_dimension001

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers035 : Array Nat := #[45, 1302, 1346, 1389, 1431, 1472, 1512, 1551, 982, 1589, 2086, 2202, 2199, 2220]
def holoSigns035 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem holo_map_data_code035 :
    (directData.holoMaps[35]!.representative,
      directData.holoMaps[35]!.pairNumbers,
      directData.holoMaps[35]!.signs) =
        (2,holoNumbers035,holoSigns035) := by
  exact projection_of_list_query directData.holoMaps 35
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers035,holoSigns035) (by decide +kernel)

theorem holo_representative_code035 : directData.holoMaps[35]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers035 holoSigns035 holo_map_data_code035

theorem holo_numbers_code035 : directData.holoMaps[35]!.pairNumbers = holoNumbers035 :=
  map_numbers_of_tuple _ 2 holoNumbers035 holoSigns035 holo_map_data_code035

theorem holo_signs_code035 : directData.holoMaps[35]!.signs = holoSigns035 :=
  map_signs_of_tuple _ 2 holoNumbers035 holoSigns035 holo_map_data_code035

theorem holo_dimension_code035 :
    ((holoCoordinates directData).gram 35).dimension = 14 :=
  holo_dimension_of_queries directData 35 2 14
    holo_representative_code035 holo_gram_dimension002

theorem holo_shape_code035 :
    directData.holoMaps[35]!.representative < 5 ∧
      directData.holoMaps[35]!.signs.size = directData.holoMaps[35]!.pairNumbers.size ∧
      directData.holoMaps[35]!.pairNumbers.size =
        ((holoCoordinates directData).gram 35).dimension := by
  apply holo_shape_of_queries directData 35 2 14
    holo_representative_code035 (by decide)
  · rw [holo_signs_code035]
    decide
  · rw [holo_numbers_code035]
    decide
  · exact holo_gram_dimension002

def mixedNumbers035 : Array Nat := #[45, 1578, 1646, 1714, 1782, 1850, 1918, 1986, 1118, 2054, 2502, 2570, 2638, 2706, 2774, 2842, 2910, 3015, 2978, 3098, 3214, 3742, 3684, 3816, 3874, 4402, 4344, 4476]
def mixedSigns035 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), 1, 1, (-1), (-1), 1, 1, (-1), (-1)]

theorem mixed_map_data_code035 :
    (directData.mixedMaps[35]!.representative,
      directData.mixedMaps[35]!.pairNumbers,
      directData.mixedMaps[35]!.signs) =
        (2,mixedNumbers035,mixedSigns035) := by
  exact projection_of_list_query directData.mixedMaps 35
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers035,mixedSigns035) (by decide +kernel)

theorem mixed_representative_code035 : directData.mixedMaps[35]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers035 mixedSigns035 mixed_map_data_code035

theorem mixed_numbers_code035 : directData.mixedMaps[35]!.pairNumbers = mixedNumbers035 :=
  map_numbers_of_tuple _ 2 mixedNumbers035 mixedSigns035 mixed_map_data_code035

theorem mixed_signs_code035 : directData.mixedMaps[35]!.signs = mixedSigns035 :=
  map_signs_of_tuple _ 2 mixedNumbers035 mixedSigns035 mixed_map_data_code035

theorem mixed_dimension_code035 :
    ((mixedCoordinates directData).gram 35).dimension = 28 :=
  mixed_dimension_of_queries directData 35 2 28
    mixed_representative_code035 mixed_gram_dimension002

theorem mixed_shape_code035 :
    directData.mixedMaps[35]!.representative < 5 ∧
      directData.mixedMaps[35]!.signs.size = directData.mixedMaps[35]!.pairNumbers.size ∧
      directData.mixedMaps[35]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 35).dimension := by
  apply mixed_shape_of_queries directData 35 2 28
    mixed_representative_code035 (by decide)
  · rw [mixed_signs_code035]
    decide
  · rw [mixed_numbers_code035]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers036 : Array Nat := #[34, 288, 351, 413, 474, 1932, 2147, 2262, 536, 761, 1153, 963, 1249, 1205]
def holoSigns036 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code036 :
    (directData.holoMaps[36]!.representative,
      directData.holoMaps[36]!.pairNumbers,
      directData.holoMaps[36]!.signs) =
        (2,holoNumbers036,holoSigns036) := by
  exact projection_of_list_query directData.holoMaps 36
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers036,holoSigns036) (by decide +kernel)

theorem holo_representative_code036 : directData.holoMaps[36]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers036 holoSigns036 holo_map_data_code036

theorem holo_numbers_code036 : directData.holoMaps[36]!.pairNumbers = holoNumbers036 :=
  map_numbers_of_tuple _ 2 holoNumbers036 holoSigns036 holo_map_data_code036

theorem holo_signs_code036 : directData.holoMaps[36]!.signs = holoSigns036 :=
  map_signs_of_tuple _ 2 holoNumbers036 holoSigns036 holo_map_data_code036

theorem holo_dimension_code036 :
    ((holoCoordinates directData).gram 36).dimension = 14 :=
  holo_dimension_of_queries directData 36 2 14
    holo_representative_code036 holo_gram_dimension002

theorem holo_shape_code036 :
    directData.holoMaps[36]!.representative < 5 ∧
      directData.holoMaps[36]!.signs.size = directData.holoMaps[36]!.pairNumbers.size ∧
      directData.holoMaps[36]!.pairNumbers.size =
        ((holoCoordinates directData).gram 36).dimension := by
  apply holo_shape_of_queries directData 36 2 14
    holo_representative_code036 (by decide)
  · rw [holo_signs_code036]
    decide
  · rw [holo_numbers_code036]
    decide
  · exact holo_gram_dimension002

def mixedNumbers036 : Array Nat := #[34, 298, 366, 434, 502, 2793, 3473, 4153, 572, 839, 2014, 2082, 2150, 2218, 3123, 3803, 4483, 2278, 2357, 2420, 1561, 1825, 1898, 1964, 1099, 1363, 1436, 1502]
def mixedSigns036 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code036 :
    (directData.mixedMaps[36]!.representative,
      directData.mixedMaps[36]!.pairNumbers,
      directData.mixedMaps[36]!.signs) =
        (2,mixedNumbers036,mixedSigns036) := by
  exact projection_of_list_query directData.mixedMaps 36
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers036,mixedSigns036) (by decide +kernel)

theorem mixed_representative_code036 : directData.mixedMaps[36]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers036 mixedSigns036 mixed_map_data_code036

theorem mixed_numbers_code036 : directData.mixedMaps[36]!.pairNumbers = mixedNumbers036 :=
  map_numbers_of_tuple _ 2 mixedNumbers036 mixedSigns036 mixed_map_data_code036

theorem mixed_signs_code036 : directData.mixedMaps[36]!.signs = mixedSigns036 :=
  map_signs_of_tuple _ 2 mixedNumbers036 mixedSigns036 mixed_map_data_code036

theorem mixed_dimension_code036 :
    ((mixedCoordinates directData).gram 36).dimension = 28 :=
  mixed_dimension_of_queries directData 36 2 28
    mixed_representative_code036 mixed_gram_dimension002

theorem mixed_shape_code036 :
    directData.mixedMaps[36]!.representative < 5 ∧
      directData.mixedMaps[36]!.signs.size = directData.mixedMaps[36]!.pairNumbers.size ∧
      directData.mixedMaps[36]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 36).dimension := by
  apply mixed_shape_of_queries directData 36 2 28
    mixed_representative_code036 (by decide)
  · rw [mixed_signs_code036]
    decide
  · rw [mixed_numbers_code036]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers037 : Array Nat := #[304, 1586, 1720, 1758, 1788, 1475, 1175, 2157, 2217]
def holoSigns037 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code037 :
    (directData.holoMaps[37]!.representative,
      directData.holoMaps[37]!.pairNumbers,
      directData.holoMaps[37]!.signs) =
        (3,holoNumbers037,holoSigns037) := by
  exact projection_of_list_query directData.holoMaps 37
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers037,holoSigns037) (by decide +kernel)

theorem holo_representative_code037 : directData.holoMaps[37]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers037 holoSigns037 holo_map_data_code037

theorem holo_numbers_code037 : directData.holoMaps[37]!.pairNumbers = holoNumbers037 :=
  map_numbers_of_tuple _ 3 holoNumbers037 holoSigns037 holo_map_data_code037

theorem holo_signs_code037 : directData.holoMaps[37]!.signs = holoSigns037 :=
  map_signs_of_tuple _ 3 holoNumbers037 holoSigns037 holo_map_data_code037

theorem holo_dimension_code037 :
    ((holoCoordinates directData).gram 37).dimension = 9 :=
  holo_dimension_of_queries directData 37 3 9
    holo_representative_code037 holo_gram_dimension003

theorem holo_shape_code037 :
    directData.holoMaps[37]!.representative < 5 ∧
      directData.holoMaps[37]!.signs.size = directData.holoMaps[37]!.pairNumbers.size ∧
      directData.holoMaps[37]!.pairNumbers.size =
        ((holoCoordinates directData).gram 37).dimension := by
  apply holo_shape_of_queries directData 37 3 9
    holo_representative_code037 (by decide)
  · rw [holo_signs_code037]
    decide
  · rw [holo_numbers_code037]
    decide
  · exact holo_gram_dimension003

def mixedNumbers037 : Array Nat := #[314, 2051, 2315, 2388, 2454, 1853, 1385, 2513, 2777, 2850, 2916, 3086, 3035, 2975, 3483, 3813, 4143, 4473]
def mixedSigns037 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code037 :
    (directData.mixedMaps[37]!.representative,
      directData.mixedMaps[37]!.pairNumbers,
      directData.mixedMaps[37]!.signs) =
        (3,mixedNumbers037,mixedSigns037) := by
  exact projection_of_list_query directData.mixedMaps 37
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers037,mixedSigns037) (by decide +kernel)

theorem mixed_representative_code037 : directData.mixedMaps[37]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers037 mixedSigns037 mixed_map_data_code037

theorem mixed_numbers_code037 : directData.mixedMaps[37]!.pairNumbers = mixedNumbers037 :=
  map_numbers_of_tuple _ 3 mixedNumbers037 mixedSigns037 mixed_map_data_code037

theorem mixed_signs_code037 : directData.mixedMaps[37]!.signs = mixedSigns037 :=
  map_signs_of_tuple _ 3 mixedNumbers037 mixedSigns037 mixed_map_data_code037

theorem mixed_dimension_code037 :
    ((mixedCoordinates directData).gram 37).dimension = 18 :=
  mixed_dimension_of_queries directData 37 3 18
    mixed_representative_code037 mixed_gram_dimension003

theorem mixed_shape_code037 :
    directData.mixedMaps[37]!.representative < 5 ∧
      directData.mixedMaps[37]!.signs.size = directData.mixedMaps[37]!.pairNumbers.size ∧
      directData.mixedMaps[37]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 37).dimension := by
  apply mixed_shape_of_queries directData 37 3 18
    mixed_representative_code037 (by decide)
  · rw [mixed_signs_code037]
    decide
  · rw [mixed_numbers_code037]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers038 : Array Nat := #[27, 281, 344, 406, 467, 1931, 2146, 2261, 529, 754, 970, 1160, 1212, 1256]
def holoSigns038 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code038 :
    (directData.holoMaps[38]!.representative,
      directData.holoMaps[38]!.pairNumbers,
      directData.holoMaps[38]!.signs) =
        (2,holoNumbers038,holoSigns038) := by
  exact projection_of_list_query directData.holoMaps 38
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers038,holoSigns038) (by decide +kernel)

theorem holo_representative_code038 : directData.holoMaps[38]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers038 holoSigns038 holo_map_data_code038

theorem holo_numbers_code038 : directData.holoMaps[38]!.pairNumbers = holoNumbers038 :=
  map_numbers_of_tuple _ 2 holoNumbers038 holoSigns038 holo_map_data_code038

theorem holo_signs_code038 : directData.holoMaps[38]!.signs = holoSigns038 :=
  map_signs_of_tuple _ 2 holoNumbers038 holoSigns038 holo_map_data_code038

theorem holo_dimension_code038 :
    ((holoCoordinates directData).gram 38).dimension = 14 :=
  holo_dimension_of_queries directData 38 2 14
    holo_representative_code038 holo_gram_dimension002

theorem holo_shape_code038 :
    directData.holoMaps[38]!.representative < 5 ∧
      directData.holoMaps[38]!.signs.size = directData.holoMaps[38]!.pairNumbers.size ∧
      directData.holoMaps[38]!.pairNumbers.size =
        ((holoCoordinates directData).gram 38).dimension := by
  apply holo_shape_of_queries directData 38 2 14
    holo_representative_code038 (by decide)
  · rw [holo_signs_code038]
    decide
  · rw [holo_numbers_code038]
    decide
  · exact holo_gram_dimension002

def mixedNumbers038 : Array Nat := #[27, 291, 359, 427, 495, 2792, 3472, 4152, 565, 832, 1545, 1613, 1681, 1749, 3056, 3736, 4416, 1809, 1888, 1951, 1106, 1370, 1443, 1509, 2030, 2294, 2367, 2433]
def mixedSigns038 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code038 :
    (directData.mixedMaps[38]!.representative,
      directData.mixedMaps[38]!.pairNumbers,
      directData.mixedMaps[38]!.signs) =
        (2,mixedNumbers038,mixedSigns038) := by
  exact projection_of_list_query directData.mixedMaps 38
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers038,mixedSigns038) (by decide +kernel)

theorem mixed_representative_code038 : directData.mixedMaps[38]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers038 mixedSigns038 mixed_map_data_code038

theorem mixed_numbers_code038 : directData.mixedMaps[38]!.pairNumbers = mixedNumbers038 :=
  map_numbers_of_tuple _ 2 mixedNumbers038 mixedSigns038 mixed_map_data_code038

theorem mixed_signs_code038 : directData.mixedMaps[38]!.signs = mixedSigns038 :=
  map_signs_of_tuple _ 2 mixedNumbers038 mixedSigns038 mixed_map_data_code038

theorem mixed_dimension_code038 :
    ((mixedCoordinates directData).gram 38).dimension = 28 :=
  mixed_dimension_of_queries directData 38 2 28
    mixed_representative_code038 mixed_gram_dimension002

theorem mixed_shape_code038 :
    directData.mixedMaps[38]!.representative < 5 ∧
      directData.mixedMaps[38]!.signs.size = directData.mixedMaps[38]!.pairNumbers.size ∧
      directData.mixedMaps[38]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 38).dimension := by
  apply mixed_shape_of_queries directData 38 2 28
    mixed_representative_code038 (by decide)
  · rw [mixed_signs_code038]
    decide
  · rw [mixed_numbers_code038]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers039 : Array Nat := #[303, 1306, 1468, 1513, 1550, 1176, 1727, 2156, 2206]
def holoSigns039 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code039 :
    (directData.holoMaps[39]!.representative,
      directData.holoMaps[39]!.pairNumbers,
      directData.holoMaps[39]!.signs) =
        (3,holoNumbers039,holoSigns039) := by
  exact projection_of_list_query directData.holoMaps 39
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers039,holoSigns039) (by decide +kernel)

theorem holo_representative_code039 : directData.holoMaps[39]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers039 holoSigns039 holo_map_data_code039

theorem holo_numbers_code039 : directData.holoMaps[39]!.pairNumbers = holoNumbers039 :=
  map_numbers_of_tuple _ 3 holoNumbers039 holoSigns039 holo_map_data_code039

theorem holo_signs_code039 : directData.holoMaps[39]!.signs = holoSigns039 :=
  map_signs_of_tuple _ 3 holoNumbers039 holoSigns039 holo_map_data_code039

theorem holo_dimension_code039 :
    ((holoCoordinates directData).gram 39).dimension = 9 :=
  holo_dimension_of_queries directData 39 3 9
    holo_representative_code039 holo_gram_dimension003

theorem holo_shape_code039 :
    directData.holoMaps[39]!.representative < 5 ∧
      directData.holoMaps[39]!.signs.size = directData.holoMaps[39]!.pairNumbers.size ∧
      directData.holoMaps[39]!.pairNumbers.size =
        ((holoCoordinates directData).gram 39).dimension := by
  apply holo_shape_of_queries directData 39 3 9
    holo_representative_code039 (by decide)
  · rw [holo_signs_code039]
    decide
  · rw [holo_numbers_code039]
    decide
  · exact holo_gram_dimension003

def mixedNumbers039 : Array Nat := #[313, 1582, 1846, 1919, 1985, 1386, 2322, 2506, 2770, 2843, 2909, 3019, 2982, 3102, 3482, 3746, 4142, 4406]
def mixedSigns039 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code039 :
    (directData.mixedMaps[39]!.representative,
      directData.mixedMaps[39]!.pairNumbers,
      directData.mixedMaps[39]!.signs) =
        (3,mixedNumbers039,mixedSigns039) := by
  exact projection_of_list_query directData.mixedMaps 39
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers039,mixedSigns039) (by decide +kernel)

theorem mixed_representative_code039 : directData.mixedMaps[39]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers039 mixedSigns039 mixed_map_data_code039

theorem mixed_numbers_code039 : directData.mixedMaps[39]!.pairNumbers = mixedNumbers039 :=
  map_numbers_of_tuple _ 3 mixedNumbers039 mixedSigns039 mixed_map_data_code039

theorem mixed_signs_code039 : directData.mixedMaps[39]!.signs = mixedSigns039 :=
  map_signs_of_tuple _ 3 mixedNumbers039 mixedSigns039 mixed_map_data_code039

theorem mixed_dimension_code039 :
    ((mixedCoordinates directData).gram 39).dimension = 18 :=
  mixed_dimension_of_queries directData 39 3 18
    mixed_representative_code039 mixed_gram_dimension003

theorem mixed_shape_code039 :
    directData.mixedMaps[39]!.representative < 5 ∧
      directData.mixedMaps[39]!.signs.size = directData.mixedMaps[39]!.pairNumbers.size ∧
      directData.mixedMaps[39]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 39).dimension := by
  apply mixed_shape_of_queries directData 39 3 18
    mixed_representative_code039 (by decide)
  · rw [mixed_signs_code039]
    decide
  · rw [mixed_numbers_code039]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers040 : Array Nat := #[31, 96, 354, 593, 816, 1851, 2096, 2241, 164, 227, 1009, 960, 1108, 1061]
def holoSigns040 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code040 :
    (directData.holoMaps[40]!.representative,
      directData.holoMaps[40]!.pairNumbers,
      directData.holoMaps[40]!.signs) =
        (2,holoNumbers040,holoSigns040) := by
  exact projection_of_list_query directData.holoMaps 40
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers040,holoSigns040) (by decide +kernel)

theorem holo_representative_code040 : directData.holoMaps[40]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers040 holoSigns040 holo_map_data_code040

theorem holo_numbers_code040 : directData.holoMaps[40]!.pairNumbers = holoNumbers040 :=
  map_numbers_of_tuple _ 2 holoNumbers040 holoSigns040 holo_map_data_code040

theorem holo_signs_code040 : directData.holoMaps[40]!.signs = holoSigns040 :=
  map_signs_of_tuple _ 2 holoNumbers040 holoSigns040 holo_map_data_code040

theorem holo_dimension_code040 :
    ((holoCoordinates directData).gram 40).dimension = 14 :=
  holo_dimension_of_queries directData 40 2 14
    holo_representative_code040 holo_gram_dimension002

theorem holo_shape_code040 :
    directData.holoMaps[40]!.representative < 5 ∧
      directData.holoMaps[40]!.signs.size = directData.holoMaps[40]!.pairNumbers.size ∧
      directData.holoMaps[40]!.pairNumbers.size =
        ((holoCoordinates directData).gram 40).dimension := by
  apply holo_shape_of_queries directData 40 2 14
    holo_representative_code040 (by decide)
  · rw [holo_signs_code040]
    decide
  · rw [holo_numbers_code040]
    decide
  · exact holo_gram_dimension002

def mixedNumbers040 : Array Nat := #[31, 97, 369, 638, 907, 2592, 3272, 3952, 167, 233, 2011, 2283, 2354, 2425, 3120, 3800, 4480, 2077, 2147, 2213, 1558, 1624, 1694, 1760, 1096, 1162, 1232, 1298]
def mixedSigns040 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code040 :
    (directData.mixedMaps[40]!.representative,
      directData.mixedMaps[40]!.pairNumbers,
      directData.mixedMaps[40]!.signs) =
        (2,mixedNumbers040,mixedSigns040) := by
  exact projection_of_list_query directData.mixedMaps 40
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers040,mixedSigns040) (by decide +kernel)

theorem mixed_representative_code040 : directData.mixedMaps[40]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers040 mixedSigns040 mixed_map_data_code040

theorem mixed_numbers_code040 : directData.mixedMaps[40]!.pairNumbers = mixedNumbers040 :=
  map_numbers_of_tuple _ 2 mixedNumbers040 mixedSigns040 mixed_map_data_code040

theorem mixed_signs_code040 : directData.mixedMaps[40]!.signs = mixedSigns040 :=
  map_signs_of_tuple _ 2 mixedNumbers040 mixedSigns040 mixed_map_data_code040

theorem mixed_dimension_code040 :
    ((mixedCoordinates directData).gram 40).dimension = 28 :=
  mixed_dimension_of_queries directData 40 2 28
    mixed_representative_code040 mixed_gram_dimension002

theorem mixed_shape_code040 :
    directData.mixedMaps[40]!.representative < 5 ∧
      directData.mixedMaps[40]!.signs.size = directData.mixedMaps[40]!.pairNumbers.size ∧
      directData.mixedMaps[40]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 40).dimension := by
  apply mixed_shape_of_queries directData 40 2 28
    mixed_representative_code040 (by decide)
  · rw [mixed_signs_code040]
    decide
  · rw [mixed_numbers_code040]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers041 : Array Nat := #[112, 1583, 1618, 1656, 1689, 1352, 1031, 2106, 2214]
def holoSigns041 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1]

theorem holo_map_data_code041 :
    (directData.holoMaps[41]!.representative,
      directData.holoMaps[41]!.pairNumbers,
      directData.holoMaps[41]!.signs) =
        (3,holoNumbers041,holoSigns041) := by
  exact projection_of_list_query directData.holoMaps 41
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers041,holoSigns041) (by decide +kernel)

theorem holo_representative_code041 : directData.holoMaps[41]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers041 holoSigns041 holo_map_data_code041

theorem holo_numbers_code041 : directData.holoMaps[41]!.pairNumbers = holoNumbers041 :=
  map_numbers_of_tuple _ 3 holoNumbers041 holoSigns041 holo_map_data_code041

theorem holo_signs_code041 : directData.holoMaps[41]!.signs = holoSigns041 :=
  map_signs_of_tuple _ 3 holoNumbers041 holoSigns041 holo_map_data_code041

theorem holo_dimension_code041 :
    ((holoCoordinates directData).gram 41).dimension = 9 :=
  holo_dimension_of_queries directData 41 3 9
    holo_representative_code041 holo_gram_dimension003

theorem holo_shape_code041 :
    directData.holoMaps[41]!.representative < 5 ∧
      directData.holoMaps[41]!.signs.size = directData.holoMaps[41]!.pairNumbers.size ∧
      directData.holoMaps[41]!.pairNumbers.size =
        ((holoCoordinates directData).gram 41).dimension := by
  apply holo_shape_of_queries directData 41 3 9
    holo_representative_code041 (by decide)
  · rw [holo_signs_code041]
    decide
  · rw [holo_numbers_code041]
    decide
  · exact holo_gram_dimension003

def mixedNumbers041 : Array Nat := #[113, 2048, 2114, 2184, 2250, 1652, 1184, 2510, 2576, 2646, 2712, 3083, 3032, 2972, 3282, 3810, 3942, 4470]
def mixedSigns041 : Array Int := #[1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1, 1, (-1), (-1), 1, 1, 1, 1]

theorem mixed_map_data_code041 :
    (directData.mixedMaps[41]!.representative,
      directData.mixedMaps[41]!.pairNumbers,
      directData.mixedMaps[41]!.signs) =
        (3,mixedNumbers041,mixedSigns041) := by
  exact projection_of_list_query directData.mixedMaps 41
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers041,mixedSigns041) (by decide +kernel)

theorem mixed_representative_code041 : directData.mixedMaps[41]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers041 mixedSigns041 mixed_map_data_code041

theorem mixed_numbers_code041 : directData.mixedMaps[41]!.pairNumbers = mixedNumbers041 :=
  map_numbers_of_tuple _ 3 mixedNumbers041 mixedSigns041 mixed_map_data_code041

theorem mixed_signs_code041 : directData.mixedMaps[41]!.signs = mixedSigns041 :=
  map_signs_of_tuple _ 3 mixedNumbers041 mixedSigns041 mixed_map_data_code041

theorem mixed_dimension_code041 :
    ((mixedCoordinates directData).gram 41).dimension = 18 :=
  mixed_dimension_of_queries directData 41 3 18
    mixed_representative_code041 mixed_gram_dimension003

theorem mixed_shape_code041 :
    directData.mixedMaps[41]!.representative < 5 ∧
      directData.mixedMaps[41]!.signs.size = directData.mixedMaps[41]!.pairNumbers.size ∧
      directData.mixedMaps[41]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 41).dimension := by
  apply mixed_shape_of_queries directData 41 3 18
    mixed_representative_code041 (by decide)
  · rw [mixed_signs_code041]
    decide
  · rw [mixed_numbers_code041]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers042 : Array Nat := #[24, 89, 347, 586, 809, 1850, 2095, 2240, 157, 220, 967, 1016, 1068, 1115]
def holoSigns042 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1)]

theorem holo_map_data_code042 :
    (directData.holoMaps[42]!.representative,
      directData.holoMaps[42]!.pairNumbers,
      directData.holoMaps[42]!.signs) =
        (2,holoNumbers042,holoSigns042) := by
  exact projection_of_list_query directData.holoMaps 42
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,holoNumbers042,holoSigns042) (by decide +kernel)

theorem holo_representative_code042 : directData.holoMaps[42]!.representative = 2 :=
  map_representative_of_tuple _ 2 holoNumbers042 holoSigns042 holo_map_data_code042

theorem holo_numbers_code042 : directData.holoMaps[42]!.pairNumbers = holoNumbers042 :=
  map_numbers_of_tuple _ 2 holoNumbers042 holoSigns042 holo_map_data_code042

theorem holo_signs_code042 : directData.holoMaps[42]!.signs = holoSigns042 :=
  map_signs_of_tuple _ 2 holoNumbers042 holoSigns042 holo_map_data_code042

theorem holo_dimension_code042 :
    ((holoCoordinates directData).gram 42).dimension = 14 :=
  holo_dimension_of_queries directData 42 2 14
    holo_representative_code042 holo_gram_dimension002

theorem holo_shape_code042 :
    directData.holoMaps[42]!.representative < 5 ∧
      directData.holoMaps[42]!.signs.size = directData.holoMaps[42]!.pairNumbers.size ∧
      directData.holoMaps[42]!.pairNumbers.size =
        ((holoCoordinates directData).gram 42).dimension := by
  apply holo_shape_of_queries directData 42 2 14
    holo_representative_code042 (by decide)
  · rw [holo_signs_code042]
    decide
  · rw [holo_numbers_code042]
    decide
  · exact holo_gram_dimension002

def mixedNumbers042 : Array Nat := #[24, 90, 362, 631, 900, 2591, 3271, 3951, 160, 226, 1542, 1814, 1885, 1956, 3053, 3733, 4413, 1608, 1678, 1744, 1103, 1169, 1239, 1305, 2027, 2093, 2163, 2229]
def mixedSigns042 : Array Int := #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code042 :
    (directData.mixedMaps[42]!.representative,
      directData.mixedMaps[42]!.pairNumbers,
      directData.mixedMaps[42]!.signs) =
        (2,mixedNumbers042,mixedSigns042) := by
  exact projection_of_list_query directData.mixedMaps 42
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (2,mixedNumbers042,mixedSigns042) (by decide +kernel)

theorem mixed_representative_code042 : directData.mixedMaps[42]!.representative = 2 :=
  map_representative_of_tuple _ 2 mixedNumbers042 mixedSigns042 mixed_map_data_code042

theorem mixed_numbers_code042 : directData.mixedMaps[42]!.pairNumbers = mixedNumbers042 :=
  map_numbers_of_tuple _ 2 mixedNumbers042 mixedSigns042 mixed_map_data_code042

theorem mixed_signs_code042 : directData.mixedMaps[42]!.signs = mixedSigns042 :=
  map_signs_of_tuple _ 2 mixedNumbers042 mixedSigns042 mixed_map_data_code042

theorem mixed_dimension_code042 :
    ((mixedCoordinates directData).gram 42).dimension = 28 :=
  mixed_dimension_of_queries directData 42 2 28
    mixed_representative_code042 mixed_gram_dimension002

theorem mixed_shape_code042 :
    directData.mixedMaps[42]!.representative < 5 ∧
      directData.mixedMaps[42]!.signs.size = directData.mixedMaps[42]!.pairNumbers.size ∧
      directData.mixedMaps[42]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 42).dimension := by
  apply mixed_shape_of_queries directData 42 2 28
    mixed_representative_code042 (by decide)
  · rw [mixed_signs_code042]
    decide
  · rw [mixed_numbers_code042]
    decide
  · exact mixed_gram_dimension002

end PauliDirectGramDraft.FiniteBlockCertificates.Codes032Data
