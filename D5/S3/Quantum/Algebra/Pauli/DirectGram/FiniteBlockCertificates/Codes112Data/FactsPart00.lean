/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes112Data/FactsPart00.holo_map_data_code112
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers112 : Array Nat := #[792, 1608, 1803, 1776, 1745, 1572, 1286, 2054, 1991]
def holoSigns112 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code112 :
    (directData.holoMaps[112]!.representative,
      directData.holoMaps[112]!.pairNumbers,
      directData.holoMaps[112]!.signs) =
        (3,holoNumbers112,holoSigns112) := by
  exact projection_of_list_query directData.holoMaps 112
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers112,holoSigns112) (by decide +kernel)

theorem holo_representative_code112 : directData.holoMaps[112]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers112 holoSigns112 holo_map_data_code112

theorem holo_numbers_code112 : directData.holoMaps[112]!.pairNumbers = holoNumbers112 :=
  map_numbers_of_tuple _ 3 holoNumbers112 holoSigns112 holo_map_data_code112

theorem holo_signs_code112 : directData.holoMaps[112]!.signs = holoSigns112 :=
  map_signs_of_tuple _ 3 holoNumbers112 holoSigns112 holo_map_data_code112

theorem holo_dimension_code112 :
    ((holoCoordinates directData).gram 112).dimension = 9 :=
  holo_dimension_of_queries directData 112 3 9
    holo_representative_code112 holo_gram_dimension003

theorem holo_shape_code112 :
    directData.holoMaps[112]!.representative < 5 ∧
      directData.holoMaps[112]!.signs.size = directData.holoMaps[112]!.pairNumbers.size ∧
      directData.holoMaps[112]!.pairNumbers.size =
        ((holoCoordinates directData).gram 112).dimension := by
  apply holo_shape_of_queries directData 112 3 9
    holo_representative_code112 (by decide)
  · rw [holo_signs_code112]
    decide
  · rw [holo_numbers_code112]
    decide
  · exact holo_gram_dimension003

def mixedNumbers112 : Array Nat := #[870, 2073, 2469, 2406, 2340, 2007, 1539, 3855, 4251, 4188, 4122, 4434, 4377, 4317, 3597, 3795, 2937, 3135]
def mixedSigns112 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code112 :
    (directData.mixedMaps[112]!.representative,
      directData.mixedMaps[112]!.pairNumbers,
      directData.mixedMaps[112]!.signs) =
        (3,mixedNumbers112,mixedSigns112) := by
  exact projection_of_list_query directData.mixedMaps 112
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers112,mixedSigns112) (by decide +kernel)

theorem mixed_representative_code112 : directData.mixedMaps[112]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers112 mixedSigns112 mixed_map_data_code112

theorem mixed_numbers_code112 : directData.mixedMaps[112]!.pairNumbers = mixedNumbers112 :=
  map_numbers_of_tuple _ 3 mixedNumbers112 mixedSigns112 mixed_map_data_code112

theorem mixed_signs_code112 : directData.mixedMaps[112]!.signs = mixedSigns112 :=
  map_signs_of_tuple _ 3 mixedNumbers112 mixedSigns112 mixed_map_data_code112

theorem mixed_dimension_code112 :
    ((mixedCoordinates directData).gram 112).dimension = 18 :=
  mixed_dimension_of_queries directData 112 3 18
    mixed_representative_code112 mixed_gram_dimension003

theorem mixed_shape_code112 :
    directData.mixedMaps[112]!.representative < 5 ∧
      directData.mixedMaps[112]!.signs.size = directData.mixedMaps[112]!.pairNumbers.size ∧
      directData.mixedMaps[112]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 112).dimension := by
  apply mixed_shape_of_queries directData 112 3 18
    mixed_representative_code112 (by decide)
  · rw [mixed_signs_code112]
    decide
  · rw [mixed_numbers_code112]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers113 : Array Nat := #[782, 1598, 1793, 1766, 1735, 1562, 1276, 2001, 2064]
def holoSigns113 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code113 :
    (directData.holoMaps[113]!.representative,
      directData.holoMaps[113]!.pairNumbers,
      directData.holoMaps[113]!.signs) =
        (3,holoNumbers113,holoSigns113) := by
  exact projection_of_list_query directData.holoMaps 113
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers113,holoSigns113) (by decide +kernel)

theorem holo_representative_code113 : directData.holoMaps[113]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers113 holoSigns113 holo_map_data_code113

theorem holo_numbers_code113 : directData.holoMaps[113]!.pairNumbers = holoNumbers113 :=
  map_numbers_of_tuple _ 3 holoNumbers113 holoSigns113 holo_map_data_code113

theorem holo_signs_code113 : directData.holoMaps[113]!.signs = holoSigns113 :=
  map_signs_of_tuple _ 3 holoNumbers113 holoSigns113 holo_map_data_code113

theorem holo_dimension_code113 :
    ((holoCoordinates directData).gram 113).dimension = 9 :=
  holo_dimension_of_queries directData 113 3 9
    holo_representative_code113 holo_gram_dimension003

theorem holo_shape_code113 :
    directData.holoMaps[113]!.representative < 5 ∧
      directData.holoMaps[113]!.signs.size = directData.holoMaps[113]!.pairNumbers.size ∧
      directData.holoMaps[113]!.pairNumbers.size =
        ((holoCoordinates directData).gram 113).dimension := by
  apply holo_shape_of_queries directData 113 3 9
    holo_representative_code113 (by decide)
  · rw [holo_signs_code113]
    decide
  · rw [holo_numbers_code113]
    decide
  · exact holo_gram_dimension003

def mixedNumbers113 : Array Nat := #[860, 2063, 2459, 2396, 2330, 1997, 1529, 3185, 3581, 3518, 3452, 3764, 3707, 3647, 2947, 3145, 4267, 4465]
def mixedSigns113 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code113 :
    (directData.mixedMaps[113]!.representative,
      directData.mixedMaps[113]!.pairNumbers,
      directData.mixedMaps[113]!.signs) =
        (3,mixedNumbers113,mixedSigns113) := by
  exact projection_of_list_query directData.mixedMaps 113
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers113,mixedSigns113) (by decide +kernel)

theorem mixed_representative_code113 : directData.mixedMaps[113]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers113 mixedSigns113 mixed_map_data_code113

theorem mixed_numbers_code113 : directData.mixedMaps[113]!.pairNumbers = mixedNumbers113 :=
  map_numbers_of_tuple _ 3 mixedNumbers113 mixedSigns113 mixed_map_data_code113

theorem mixed_signs_code113 : directData.mixedMaps[113]!.signs = mixedSigns113 :=
  map_signs_of_tuple _ 3 mixedNumbers113 mixedSigns113 mixed_map_data_code113

theorem mixed_dimension_code113 :
    ((mixedCoordinates directData).gram 113).dimension = 18 :=
  mixed_dimension_of_queries directData 113 3 18
    mixed_representative_code113 mixed_gram_dimension003

theorem mixed_shape_code113 :
    directData.mixedMaps[113]!.representative < 5 ∧
      directData.mixedMaps[113]!.signs.size = directData.mixedMaps[113]!.pairNumbers.size ∧
      directData.mixedMaps[113]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 113).dimension := by
  apply mixed_shape_of_queries directData 113 3 18
    mixed_representative_code113 (by decide)
  · rw [mixed_signs_code113]
    decide
  · rw [mixed_numbers_code113]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers114 : Array Nat := #[791, 1328, 1565, 1531, 1493, 1287, 1810, 2033, 1990]
def holoSigns114 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code114 :
    (directData.holoMaps[114]!.representative,
      directData.holoMaps[114]!.pairNumbers,
      directData.holoMaps[114]!.signs) =
        (3,holoNumbers114,holoSigns114) := by
  exact projection_of_list_query directData.holoMaps 114
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers114,holoSigns114) (by decide +kernel)

theorem holo_representative_code114 : directData.holoMaps[114]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers114 holoSigns114 holo_map_data_code114

theorem holo_numbers_code114 : directData.holoMaps[114]!.pairNumbers = holoNumbers114 :=
  map_numbers_of_tuple _ 3 holoNumbers114 holoSigns114 holo_map_data_code114

theorem holo_signs_code114 : directData.holoMaps[114]!.signs = holoSigns114 :=
  map_signs_of_tuple _ 3 holoNumbers114 holoSigns114 holo_map_data_code114

theorem holo_dimension_code114 :
    ((holoCoordinates directData).gram 114).dimension = 9 :=
  holo_dimension_of_queries directData 114 3 9
    holo_representative_code114 holo_gram_dimension003

theorem holo_shape_code114 :
    directData.holoMaps[114]!.representative < 5 ∧
      directData.holoMaps[114]!.signs.size = directData.holoMaps[114]!.pairNumbers.size ∧
      directData.holoMaps[114]!.pairNumbers.size =
        ((holoCoordinates directData).gram 114).dimension := by
  apply holo_shape_of_queries directData 114 3 9
    holo_representative_code114 (by decide)
  · rw [holo_signs_code114]
    decide
  · rw [holo_numbers_code114]
    decide
  · exact holo_gram_dimension003

def mixedNumbers114 : Array Nat := #[869, 1604, 2000, 1937, 1871, 1540, 2476, 3848, 4244, 4181, 4115, 4367, 4324, 4444, 3596, 3728, 2936, 3068]
def mixedSigns114 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code114 :
    (directData.mixedMaps[114]!.representative,
      directData.mixedMaps[114]!.pairNumbers,
      directData.mixedMaps[114]!.signs) =
        (3,mixedNumbers114,mixedSigns114) := by
  exact projection_of_list_query directData.mixedMaps 114
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers114,mixedSigns114) (by decide +kernel)

theorem mixed_representative_code114 : directData.mixedMaps[114]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers114 mixedSigns114 mixed_map_data_code114

theorem mixed_numbers_code114 : directData.mixedMaps[114]!.pairNumbers = mixedNumbers114 :=
  map_numbers_of_tuple _ 3 mixedNumbers114 mixedSigns114 mixed_map_data_code114

theorem mixed_signs_code114 : directData.mixedMaps[114]!.signs = mixedSigns114 :=
  map_signs_of_tuple _ 3 mixedNumbers114 mixedSigns114 mixed_map_data_code114

theorem mixed_dimension_code114 :
    ((mixedCoordinates directData).gram 114).dimension = 18 :=
  mixed_dimension_of_queries directData 114 3 18
    mixed_representative_code114 mixed_gram_dimension003

theorem mixed_shape_code114 :
    directData.mixedMaps[114]!.representative < 5 ∧
      directData.mixedMaps[114]!.signs.size = directData.mixedMaps[114]!.pairNumbers.size ∧
      directData.mixedMaps[114]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 114).dimension := by
  apply mixed_shape_of_queries directData 114 3 18
    mixed_representative_code114 (by decide)
  · rw [mixed_signs_code114]
    decide
  · rw [mixed_numbers_code114]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers115 : Array Nat := #[781, 1318, 1555, 1521, 1483, 1277, 1800, 2000, 2043]
def holoSigns115 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code115 :
    (directData.holoMaps[115]!.representative,
      directData.holoMaps[115]!.pairNumbers,
      directData.holoMaps[115]!.signs) =
        (3,holoNumbers115,holoSigns115) := by
  exact projection_of_list_query directData.holoMaps 115
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers115,holoSigns115) (by decide +kernel)

theorem holo_representative_code115 : directData.holoMaps[115]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers115 holoSigns115 holo_map_data_code115

theorem holo_numbers_code115 : directData.holoMaps[115]!.pairNumbers = holoNumbers115 :=
  map_numbers_of_tuple _ 3 holoNumbers115 holoSigns115 holo_map_data_code115

theorem holo_signs_code115 : directData.holoMaps[115]!.signs = holoSigns115 :=
  map_signs_of_tuple _ 3 holoNumbers115 holoSigns115 holo_map_data_code115

theorem holo_dimension_code115 :
    ((holoCoordinates directData).gram 115).dimension = 9 :=
  holo_dimension_of_queries directData 115 3 9
    holo_representative_code115 holo_gram_dimension003

theorem holo_shape_code115 :
    directData.holoMaps[115]!.representative < 5 ∧
      directData.holoMaps[115]!.signs.size = directData.holoMaps[115]!.pairNumbers.size ∧
      directData.holoMaps[115]!.pairNumbers.size =
        ((holoCoordinates directData).gram 115).dimension := by
  apply holo_shape_of_queries directData 115 3 9
    holo_representative_code115 (by decide)
  · rw [holo_signs_code115]
    decide
  · rw [holo_numbers_code115]
    decide
  · exact holo_gram_dimension003

def mixedNumbers115 : Array Nat := #[859, 1594, 1990, 1927, 1861, 1530, 2466, 3178, 3574, 3511, 3445, 3697, 3654, 3774, 2946, 3078, 4266, 4398]
def mixedSigns115 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code115 :
    (directData.mixedMaps[115]!.representative,
      directData.mixedMaps[115]!.pairNumbers,
      directData.mixedMaps[115]!.signs) =
        (3,mixedNumbers115,mixedSigns115) := by
  exact projection_of_list_query directData.mixedMaps 115
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers115,mixedSigns115) (by decide +kernel)

theorem mixed_representative_code115 : directData.mixedMaps[115]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers115 mixedSigns115 mixed_map_data_code115

theorem mixed_numbers_code115 : directData.mixedMaps[115]!.pairNumbers = mixedNumbers115 :=
  map_numbers_of_tuple _ 3 mixedNumbers115 mixedSigns115 mixed_map_data_code115

theorem mixed_signs_code115 : directData.mixedMaps[115]!.signs = mixedSigns115 :=
  map_signs_of_tuple _ 3 mixedNumbers115 mixedSigns115 mixed_map_data_code115

theorem mixed_dimension_code115 :
    ((mixedCoordinates directData).gram 115).dimension = 18 :=
  mixed_dimension_of_queries directData 115 3 18
    mixed_representative_code115 mixed_gram_dimension003

theorem mixed_shape_code115 :
    directData.mixedMaps[115]!.representative < 5 ∧
      directData.mixedMaps[115]!.signs.size = directData.mixedMaps[115]!.pairNumbers.size ∧
      directData.mixedMaps[115]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 115).dimension := by
  apply mixed_shape_of_queries directData 115 3 18
    mixed_representative_code115 (by decide)
  · rw [mixed_signs_code115]
    decide
  · rw [mixed_numbers_code115]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers116 : Array Nat := #[566, 1607, 1772, 1746, 1807, 1534, 1241, 2053, 1967]
def holoSigns116 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code116 :
    (directData.holoMaps[116]!.representative,
      directData.holoMaps[116]!.pairNumbers,
      directData.holoMaps[116]!.signs) =
        (3,holoNumbers116,holoSigns116) := by
  exact projection_of_list_query directData.holoMaps 116
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers116,holoSigns116) (by decide +kernel)

theorem holo_representative_code116 : directData.holoMaps[116]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers116 holoSigns116 holo_map_data_code116

theorem holo_numbers_code116 : directData.holoMaps[116]!.pairNumbers = holoNumbers116 :=
  map_numbers_of_tuple _ 3 holoNumbers116 holoSigns116 holo_map_data_code116

theorem holo_signs_code116 : directData.holoMaps[116]!.signs = holoSigns116 :=
  map_signs_of_tuple _ 3 holoNumbers116 holoSigns116 holo_map_data_code116

theorem holo_dimension_code116 :
    ((holoCoordinates directData).gram 116).dimension = 9 :=
  holo_dimension_of_queries directData 116 3 9
    holo_representative_code116 holo_gram_dimension003

theorem holo_shape_code116 :
    directData.holoMaps[116]!.representative < 5 ∧
      directData.holoMaps[116]!.signs.size = directData.holoMaps[116]!.pairNumbers.size ∧
      directData.holoMaps[116]!.pairNumbers.size =
        ((holoCoordinates directData).gram 116).dimension := by
  apply holo_shape_of_queries directData 116 3 9
    holo_representative_code116 (by decide)
  · rw [holo_signs_code116]
    decide
  · rw [holo_numbers_code116]
    decide
  · exact holo_gram_dimension003

def mixedNumbers116 : Array Nat := #[602, 2072, 2402, 2341, 2473, 1940, 1472, 3854, 4184, 4123, 4255, 4430, 4376, 4316, 3530, 3794, 2870, 3134]
def mixedSigns116 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code116 :
    (directData.mixedMaps[116]!.representative,
      directData.mixedMaps[116]!.pairNumbers,
      directData.mixedMaps[116]!.signs) =
        (3,mixedNumbers116,mixedSigns116) := by
  exact projection_of_list_query directData.mixedMaps 116
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers116,mixedSigns116) (by decide +kernel)

theorem mixed_representative_code116 : directData.mixedMaps[116]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers116 mixedSigns116 mixed_map_data_code116

theorem mixed_numbers_code116 : directData.mixedMaps[116]!.pairNumbers = mixedNumbers116 :=
  map_numbers_of_tuple _ 3 mixedNumbers116 mixedSigns116 mixed_map_data_code116

theorem mixed_signs_code116 : directData.mixedMaps[116]!.signs = mixedSigns116 :=
  map_signs_of_tuple _ 3 mixedNumbers116 mixedSigns116 mixed_map_data_code116

theorem mixed_dimension_code116 :
    ((mixedCoordinates directData).gram 116).dimension = 18 :=
  mixed_dimension_of_queries directData 116 3 18
    mixed_representative_code116 mixed_gram_dimension003

theorem mixed_shape_code116 :
    directData.mixedMaps[116]!.representative < 5 ∧
      directData.mixedMaps[116]!.signs.size = directData.mixedMaps[116]!.pairNumbers.size ∧
      directData.mixedMaps[116]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 116).dimension := by
  apply mixed_shape_of_queries directData 116 3 18
    mixed_representative_code116 (by decide)
  · rw [mixed_signs_code116]
    decide
  · rw [mixed_numbers_code116]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers117 : Array Nat := #[556, 1597, 1762, 1736, 1797, 1524, 1231, 1977, 2063]
def holoSigns117 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code117 :
    (directData.holoMaps[117]!.representative,
      directData.holoMaps[117]!.pairNumbers,
      directData.holoMaps[117]!.signs) =
        (3,holoNumbers117,holoSigns117) := by
  exact projection_of_list_query directData.holoMaps 117
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers117,holoSigns117) (by decide +kernel)

theorem holo_representative_code117 : directData.holoMaps[117]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers117 holoSigns117 holo_map_data_code117

theorem holo_numbers_code117 : directData.holoMaps[117]!.pairNumbers = holoNumbers117 :=
  map_numbers_of_tuple _ 3 holoNumbers117 holoSigns117 holo_map_data_code117

theorem holo_signs_code117 : directData.holoMaps[117]!.signs = holoSigns117 :=
  map_signs_of_tuple _ 3 holoNumbers117 holoSigns117 holo_map_data_code117

theorem holo_dimension_code117 :
    ((holoCoordinates directData).gram 117).dimension = 9 :=
  holo_dimension_of_queries directData 117 3 9
    holo_representative_code117 holo_gram_dimension003

theorem holo_shape_code117 :
    directData.holoMaps[117]!.representative < 5 ∧
      directData.holoMaps[117]!.signs.size = directData.holoMaps[117]!.pairNumbers.size ∧
      directData.holoMaps[117]!.pairNumbers.size =
        ((holoCoordinates directData).gram 117).dimension := by
  apply holo_shape_of_queries directData 117 3 9
    holo_representative_code117 (by decide)
  · rw [holo_signs_code117]
    decide
  · rw [holo_numbers_code117]
    decide
  · exact holo_gram_dimension003

def mixedNumbers117 : Array Nat := #[592, 2062, 2392, 2331, 2463, 1930, 1462, 3184, 3514, 3453, 3585, 3760, 3706, 3646, 2880, 3144, 4200, 4464]
def mixedSigns117 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code117 :
    (directData.mixedMaps[117]!.representative,
      directData.mixedMaps[117]!.pairNumbers,
      directData.mixedMaps[117]!.signs) =
        (3,mixedNumbers117,mixedSigns117) := by
  exact projection_of_list_query directData.mixedMaps 117
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers117,mixedSigns117) (by decide +kernel)

theorem mixed_representative_code117 : directData.mixedMaps[117]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers117 mixedSigns117 mixed_map_data_code117

theorem mixed_numbers_code117 : directData.mixedMaps[117]!.pairNumbers = mixedNumbers117 :=
  map_numbers_of_tuple _ 3 mixedNumbers117 mixedSigns117 mixed_map_data_code117

theorem mixed_signs_code117 : directData.mixedMaps[117]!.signs = mixedSigns117 :=
  map_signs_of_tuple _ 3 mixedNumbers117 mixedSigns117 mixed_map_data_code117

theorem mixed_dimension_code117 :
    ((mixedCoordinates directData).gram 117).dimension = 18 :=
  mixed_dimension_of_queries directData 117 3 18
    mixed_representative_code117 mixed_gram_dimension003

theorem mixed_shape_code117 :
    directData.mixedMaps[117]!.representative < 5 ∧
      directData.mixedMaps[117]!.signs.size = directData.mixedMaps[117]!.pairNumbers.size ∧
      directData.mixedMaps[117]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 117).dimension := by
  apply mixed_shape_of_queries directData 117 3 18
    mixed_representative_code117 (by decide)
  · rw [mixed_signs_code117]
    decide
  · rw [mixed_numbers_code117]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers118 : Array Nat := #[565, 1327, 1527, 1494, 1569, 1242, 1779, 2032, 1966]
def holoSigns118 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code118 :
    (directData.holoMaps[118]!.representative,
      directData.holoMaps[118]!.pairNumbers,
      directData.holoMaps[118]!.signs) =
        (3,holoNumbers118,holoSigns118) := by
  exact projection_of_list_query directData.holoMaps 118
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers118,holoSigns118) (by decide +kernel)

theorem holo_representative_code118 : directData.holoMaps[118]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers118 holoSigns118 holo_map_data_code118

theorem holo_numbers_code118 : directData.holoMaps[118]!.pairNumbers = holoNumbers118 :=
  map_numbers_of_tuple _ 3 holoNumbers118 holoSigns118 holo_map_data_code118

theorem holo_signs_code118 : directData.holoMaps[118]!.signs = holoSigns118 :=
  map_signs_of_tuple _ 3 holoNumbers118 holoSigns118 holo_map_data_code118

theorem holo_dimension_code118 :
    ((holoCoordinates directData).gram 118).dimension = 9 :=
  holo_dimension_of_queries directData 118 3 9
    holo_representative_code118 holo_gram_dimension003

theorem holo_shape_code118 :
    directData.holoMaps[118]!.representative < 5 ∧
      directData.holoMaps[118]!.signs.size = directData.holoMaps[118]!.pairNumbers.size ∧
      directData.holoMaps[118]!.pairNumbers.size =
        ((holoCoordinates directData).gram 118).dimension := by
  apply holo_shape_of_queries directData 118 3 9
    holo_representative_code118 (by decide)
  · rw [holo_signs_code118]
    decide
  · rw [holo_numbers_code118]
    decide
  · exact holo_gram_dimension003

def mixedNumbers118 : Array Nat := #[601, 1603, 1933, 1872, 2004, 1473, 2409, 3847, 4177, 4116, 4248, 4363, 4323, 4443, 3529, 3727, 2869, 3067]
def mixedSigns118 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code118 :
    (directData.mixedMaps[118]!.representative,
      directData.mixedMaps[118]!.pairNumbers,
      directData.mixedMaps[118]!.signs) =
        (3,mixedNumbers118,mixedSigns118) := by
  exact projection_of_list_query directData.mixedMaps 118
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers118,mixedSigns118) (by decide +kernel)

theorem mixed_representative_code118 : directData.mixedMaps[118]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers118 mixedSigns118 mixed_map_data_code118

theorem mixed_numbers_code118 : directData.mixedMaps[118]!.pairNumbers = mixedNumbers118 :=
  map_numbers_of_tuple _ 3 mixedNumbers118 mixedSigns118 mixed_map_data_code118

theorem mixed_signs_code118 : directData.mixedMaps[118]!.signs = mixedSigns118 :=
  map_signs_of_tuple _ 3 mixedNumbers118 mixedSigns118 mixed_map_data_code118

theorem mixed_dimension_code118 :
    ((mixedCoordinates directData).gram 118).dimension = 18 :=
  mixed_dimension_of_queries directData 118 3 18
    mixed_representative_code118 mixed_gram_dimension003

theorem mixed_shape_code118 :
    directData.mixedMaps[118]!.representative < 5 ∧
      directData.mixedMaps[118]!.signs.size = directData.mixedMaps[118]!.pairNumbers.size ∧
      directData.mixedMaps[118]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 118).dimension := by
  apply mixed_shape_of_queries directData 118 3 18
    mixed_representative_code118 (by decide)
  · rw [mixed_signs_code118]
    decide
  · rw [mixed_numbers_code118]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers119 : Array Nat := #[555, 1317, 1517, 1484, 1559, 1232, 1769, 1976, 2042]
def holoSigns119 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code119 :
    (directData.holoMaps[119]!.representative,
      directData.holoMaps[119]!.pairNumbers,
      directData.holoMaps[119]!.signs) =
        (3,holoNumbers119,holoSigns119) := by
  exact projection_of_list_query directData.holoMaps 119
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers119,holoSigns119) (by decide +kernel)

theorem holo_representative_code119 : directData.holoMaps[119]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers119 holoSigns119 holo_map_data_code119

theorem holo_numbers_code119 : directData.holoMaps[119]!.pairNumbers = holoNumbers119 :=
  map_numbers_of_tuple _ 3 holoNumbers119 holoSigns119 holo_map_data_code119

theorem holo_signs_code119 : directData.holoMaps[119]!.signs = holoSigns119 :=
  map_signs_of_tuple _ 3 holoNumbers119 holoSigns119 holo_map_data_code119

theorem holo_dimension_code119 :
    ((holoCoordinates directData).gram 119).dimension = 9 :=
  holo_dimension_of_queries directData 119 3 9
    holo_representative_code119 holo_gram_dimension003

theorem holo_shape_code119 :
    directData.holoMaps[119]!.representative < 5 ∧
      directData.holoMaps[119]!.signs.size = directData.holoMaps[119]!.pairNumbers.size ∧
      directData.holoMaps[119]!.pairNumbers.size =
        ((holoCoordinates directData).gram 119).dimension := by
  apply holo_shape_of_queries directData 119 3 9
    holo_representative_code119 (by decide)
  · rw [holo_signs_code119]
    decide
  · rw [holo_numbers_code119]
    decide
  · exact holo_gram_dimension003

def mixedNumbers119 : Array Nat := #[591, 1593, 1923, 1862, 1994, 1463, 2399, 3177, 3507, 3446, 3578, 3693, 3653, 3773, 2879, 3077, 4199, 4397]
def mixedSigns119 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code119 :
    (directData.mixedMaps[119]!.representative,
      directData.mixedMaps[119]!.pairNumbers,
      directData.mixedMaps[119]!.signs) =
        (3,mixedNumbers119,mixedSigns119) := by
  exact projection_of_list_query directData.mixedMaps 119
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers119,mixedSigns119) (by decide +kernel)

theorem mixed_representative_code119 : directData.mixedMaps[119]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers119 mixedSigns119 mixed_map_data_code119

theorem mixed_numbers_code119 : directData.mixedMaps[119]!.pairNumbers = mixedNumbers119 :=
  map_numbers_of_tuple _ 3 mixedNumbers119 mixedSigns119 mixed_map_data_code119

theorem mixed_signs_code119 : directData.mixedMaps[119]!.signs = mixedSigns119 :=
  map_signs_of_tuple _ 3 mixedNumbers119 mixedSigns119 mixed_map_data_code119

theorem mixed_dimension_code119 :
    ((mixedCoordinates directData).gram 119).dimension = 18 :=
  mixed_dimension_of_queries directData 119 3 18
    mixed_representative_code119 mixed_gram_dimension003

theorem mixed_shape_code119 :
    directData.mixedMaps[119]!.representative < 5 ∧
      directData.mixedMaps[119]!.signs.size = directData.mixedMaps[119]!.pairNumbers.size ∧
      directData.mixedMaps[119]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 119).dimension := by
  apply mixed_shape_of_queries directData 119 3 18
    mixed_representative_code119 (by decide)
  · rw [mixed_signs_code119]
    decide
  · rw [mixed_numbers_code119]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers120 : Array Nat := #[846, 1644, 1804]
def holoSigns120 : Array Int := #[1, 1, 1]

theorem holo_map_data_code120 :
    (directData.holoMaps[120]!.representative,
      directData.holoMaps[120]!.pairNumbers,
      directData.holoMaps[120]!.signs) =
        (4,holoNumbers120,holoSigns120) := by
  exact projection_of_list_query directData.holoMaps 120
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers120,holoSigns120) (by decide +kernel)

theorem holo_representative_code120 : directData.holoMaps[120]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers120 holoSigns120 holo_map_data_code120

theorem holo_numbers_code120 : directData.holoMaps[120]!.pairNumbers = holoNumbers120 :=
  map_numbers_of_tuple _ 4 holoNumbers120 holoSigns120 holo_map_data_code120

theorem holo_signs_code120 : directData.holoMaps[120]!.signs = holoSigns120 :=
  map_signs_of_tuple _ 4 holoNumbers120 holoSigns120 holo_map_data_code120

theorem holo_dimension_code120 :
    ((holoCoordinates directData).gram 120).dimension = 3 :=
  holo_dimension_of_queries directData 120 4 3
    holo_representative_code120 holo_gram_dimension004

theorem holo_shape_code120 :
    directData.holoMaps[120]!.representative < 5 ∧
      directData.holoMaps[120]!.signs.size = directData.holoMaps[120]!.pairNumbers.size ∧
      directData.holoMaps[120]!.pairNumbers.size =
        ((holoCoordinates directData).gram 120).dimension := by
  apply holo_shape_of_queries directData 120 4 3
    holo_representative_code120 (by decide)
  · rw [holo_signs_code120]
    decide
  · rw [holo_numbers_code120]
    decide
  · exact holo_gram_dimension004

def mixedNumbers120 : Array Nat := #[937, 2140, 2470, 3922, 4252, 4435]
def mixedSigns120 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code120 :
    (directData.mixedMaps[120]!.representative,
      directData.mixedMaps[120]!.pairNumbers,
      directData.mixedMaps[120]!.signs) =
        (4,mixedNumbers120,mixedSigns120) := by
  exact projection_of_list_query directData.mixedMaps 120
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers120,mixedSigns120) (by decide +kernel)

theorem mixed_representative_code120 : directData.mixedMaps[120]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers120 mixedSigns120 mixed_map_data_code120

theorem mixed_numbers_code120 : directData.mixedMaps[120]!.pairNumbers = mixedNumbers120 :=
  map_numbers_of_tuple _ 4 mixedNumbers120 mixedSigns120 mixed_map_data_code120

theorem mixed_signs_code120 : directData.mixedMaps[120]!.signs = mixedSigns120 :=
  map_signs_of_tuple _ 4 mixedNumbers120 mixedSigns120 mixed_map_data_code120

theorem mixed_dimension_code120 :
    ((mixedCoordinates directData).gram 120).dimension = 6 :=
  mixed_dimension_of_queries directData 120 4 6
    mixed_representative_code120 mixed_gram_dimension004

theorem mixed_shape_code120 :
    directData.mixedMaps[120]!.representative < 5 ∧
      directData.mixedMaps[120]!.signs.size = directData.mixedMaps[120]!.pairNumbers.size ∧
      directData.mixedMaps[120]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 120).dimension := by
  apply mixed_shape_of_queries directData 120 4 6
    mixed_representative_code120 (by decide)
  · rw [mixed_signs_code120]
    decide
  · rw [mixed_numbers_code120]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers121 : Array Nat := #[836, 1634, 1794]
def holoSigns121 : Array Int := #[1, 1, 1]

theorem holo_map_data_code121 :
    (directData.holoMaps[121]!.representative,
      directData.holoMaps[121]!.pairNumbers,
      directData.holoMaps[121]!.signs) =
        (4,holoNumbers121,holoSigns121) := by
  exact projection_of_list_query directData.holoMaps 121
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers121,holoSigns121) (by decide +kernel)

theorem holo_representative_code121 : directData.holoMaps[121]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers121 holoSigns121 holo_map_data_code121

theorem holo_numbers_code121 : directData.holoMaps[121]!.pairNumbers = holoNumbers121 :=
  map_numbers_of_tuple _ 4 holoNumbers121 holoSigns121 holo_map_data_code121

theorem holo_signs_code121 : directData.holoMaps[121]!.signs = holoSigns121 :=
  map_signs_of_tuple _ 4 holoNumbers121 holoSigns121 holo_map_data_code121

theorem holo_dimension_code121 :
    ((holoCoordinates directData).gram 121).dimension = 3 :=
  holo_dimension_of_queries directData 121 4 3
    holo_representative_code121 holo_gram_dimension004

theorem holo_shape_code121 :
    directData.holoMaps[121]!.representative < 5 ∧
      directData.holoMaps[121]!.signs.size = directData.holoMaps[121]!.pairNumbers.size ∧
      directData.holoMaps[121]!.pairNumbers.size =
        ((holoCoordinates directData).gram 121).dimension := by
  apply holo_shape_of_queries directData 121 4 3
    holo_representative_code121 (by decide)
  · rw [holo_signs_code121]
    decide
  · rw [holo_numbers_code121]
    decide
  · exact holo_gram_dimension004

def mixedNumbers121 : Array Nat := #[927, 2130, 2460, 3252, 3582, 3765]
def mixedSigns121 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code121 :
    (directData.mixedMaps[121]!.representative,
      directData.mixedMaps[121]!.pairNumbers,
      directData.mixedMaps[121]!.signs) =
        (4,mixedNumbers121,mixedSigns121) := by
  exact projection_of_list_query directData.mixedMaps 121
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers121,mixedSigns121) (by decide +kernel)

theorem mixed_representative_code121 : directData.mixedMaps[121]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers121 mixedSigns121 mixed_map_data_code121

theorem mixed_numbers_code121 : directData.mixedMaps[121]!.pairNumbers = mixedNumbers121 :=
  map_numbers_of_tuple _ 4 mixedNumbers121 mixedSigns121 mixed_map_data_code121

theorem mixed_signs_code121 : directData.mixedMaps[121]!.signs = mixedSigns121 :=
  map_signs_of_tuple _ 4 mixedNumbers121 mixedSigns121 mixed_map_data_code121

theorem mixed_dimension_code121 :
    ((mixedCoordinates directData).gram 121).dimension = 6 :=
  mixed_dimension_of_queries directData 121 4 6
    mixed_representative_code121 mixed_gram_dimension004

theorem mixed_shape_code121 :
    directData.mixedMaps[121]!.representative < 5 ∧
      directData.mixedMaps[121]!.signs.size = directData.mixedMaps[121]!.pairNumbers.size ∧
      directData.mixedMaps[121]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 121).dimension := by
  apply mixed_shape_of_queries directData 121 4 6
    mixed_representative_code121 (by decide)
  · rw [mixed_signs_code121]
    decide
  · rw [mixed_numbers_code121]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers122 : Array Nat := #[845, 1371, 1566]
def holoSigns122 : Array Int := #[1, 1, 1]

theorem holo_map_data_code122 :
    (directData.holoMaps[122]!.representative,
      directData.holoMaps[122]!.pairNumbers,
      directData.holoMaps[122]!.signs) =
        (4,holoNumbers122,holoSigns122) := by
  exact projection_of_list_query directData.holoMaps 122
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers122,holoSigns122) (by decide +kernel)

theorem holo_representative_code122 : directData.holoMaps[122]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers122 holoSigns122 holo_map_data_code122

theorem holo_numbers_code122 : directData.holoMaps[122]!.pairNumbers = holoNumbers122 :=
  map_numbers_of_tuple _ 4 holoNumbers122 holoSigns122 holo_map_data_code122

theorem holo_signs_code122 : directData.holoMaps[122]!.signs = holoSigns122 :=
  map_signs_of_tuple _ 4 holoNumbers122 holoSigns122 holo_map_data_code122

theorem holo_dimension_code122 :
    ((holoCoordinates directData).gram 122).dimension = 3 :=
  holo_dimension_of_queries directData 122 4 3
    holo_representative_code122 holo_gram_dimension004

theorem holo_shape_code122 :
    directData.holoMaps[122]!.representative < 5 ∧
      directData.holoMaps[122]!.signs.size = directData.holoMaps[122]!.pairNumbers.size ∧
      directData.holoMaps[122]!.pairNumbers.size =
        ((holoCoordinates directData).gram 122).dimension := by
  apply holo_shape_of_queries directData 122 4 3
    holo_representative_code122 (by decide)
  · rw [holo_signs_code122]
    decide
  · rw [holo_numbers_code122]
    decide
  · exact holo_gram_dimension004

def mixedNumbers122 : Array Nat := #[936, 1671, 2001, 3915, 4245, 4368]
def mixedSigns122 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code122 :
    (directData.mixedMaps[122]!.representative,
      directData.mixedMaps[122]!.pairNumbers,
      directData.mixedMaps[122]!.signs) =
        (4,mixedNumbers122,mixedSigns122) := by
  exact projection_of_list_query directData.mixedMaps 122
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers122,mixedSigns122) (by decide +kernel)

theorem mixed_representative_code122 : directData.mixedMaps[122]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers122 mixedSigns122 mixed_map_data_code122

theorem mixed_numbers_code122 : directData.mixedMaps[122]!.pairNumbers = mixedNumbers122 :=
  map_numbers_of_tuple _ 4 mixedNumbers122 mixedSigns122 mixed_map_data_code122

theorem mixed_signs_code122 : directData.mixedMaps[122]!.signs = mixedSigns122 :=
  map_signs_of_tuple _ 4 mixedNumbers122 mixedSigns122 mixed_map_data_code122

theorem mixed_dimension_code122 :
    ((mixedCoordinates directData).gram 122).dimension = 6 :=
  mixed_dimension_of_queries directData 122 4 6
    mixed_representative_code122 mixed_gram_dimension004

theorem mixed_shape_code122 :
    directData.mixedMaps[122]!.representative < 5 ∧
      directData.mixedMaps[122]!.signs.size = directData.mixedMaps[122]!.pairNumbers.size ∧
      directData.mixedMaps[122]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 122).dimension := by
  apply mixed_shape_of_queries directData 122 4 6
    mixed_representative_code122 (by decide)
  · rw [mixed_signs_code122]
    decide
  · rw [mixed_numbers_code122]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes112Data
