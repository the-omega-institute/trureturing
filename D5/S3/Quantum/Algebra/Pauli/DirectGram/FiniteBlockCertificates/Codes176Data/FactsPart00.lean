/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176Data/FactsPart00.holo_map_data_code176
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers176 : Array Nat := #[261, 1605, 1707, 1674, 1640, 1455, 1148, 2051, 1916]
def holoSigns176 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code176 :
    (directData.holoMaps[176]!.representative,
      directData.holoMaps[176]!.pairNumbers,
      directData.holoMaps[176]!.signs) =
        (3,holoNumbers176,holoSigns176) := by
  exact projection_of_list_query directData.holoMaps 176
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers176,holoSigns176) (by decide +kernel)

theorem holo_representative_code176 : directData.holoMaps[176]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers176 holoSigns176 holo_map_data_code176

theorem holo_numbers_code176 : directData.holoMaps[176]!.pairNumbers = holoNumbers176 :=
  map_numbers_of_tuple _ 3 holoNumbers176 holoSigns176 holo_map_data_code176

theorem holo_signs_code176 : directData.holoMaps[176]!.signs = holoSigns176 :=
  map_signs_of_tuple _ 3 holoNumbers176 holoSigns176 holo_map_data_code176

theorem holo_dimension_code176 :
    ((holoCoordinates directData).gram 176).dimension = 9 :=
  holo_dimension_of_queries directData 176 3 9
    holo_representative_code176 holo_gram_dimension003

theorem holo_shape_code176 :
    directData.holoMaps[176]!.representative < 5 ∧
      directData.holoMaps[176]!.signs.size = directData.holoMaps[176]!.pairNumbers.size ∧
      directData.holoMaps[176]!.pairNumbers.size =
        ((holoCoordinates directData).gram 176).dimension := by
  apply holo_shape_of_queries directData 176 3 9
    holo_representative_code176 (by decide)
  · rw [holo_signs_code176]
    decide
  · rw [holo_numbers_code176]
    decide
  · exact holo_gram_dimension003

def mixedNumbers176 : Array Nat := #[267, 2070, 2268, 2202, 2136, 1806, 1338, 3852, 4050, 3984, 3918, 4425, 4374, 4314, 3396, 3792, 2736, 3132]
def mixedSigns176 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code176 :
    (directData.mixedMaps[176]!.representative,
      directData.mixedMaps[176]!.pairNumbers,
      directData.mixedMaps[176]!.signs) =
        (3,mixedNumbers176,mixedSigns176) := by
  exact projection_of_list_query directData.mixedMaps 176
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers176,mixedSigns176) (by decide +kernel)

theorem mixed_representative_code176 : directData.mixedMaps[176]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers176 mixedSigns176 mixed_map_data_code176

theorem mixed_numbers_code176 : directData.mixedMaps[176]!.pairNumbers = mixedNumbers176 :=
  map_numbers_of_tuple _ 3 mixedNumbers176 mixedSigns176 mixed_map_data_code176

theorem mixed_signs_code176 : directData.mixedMaps[176]!.signs = mixedSigns176 :=
  map_signs_of_tuple _ 3 mixedNumbers176 mixedSigns176 mixed_map_data_code176

theorem mixed_dimension_code176 :
    ((mixedCoordinates directData).gram 176).dimension = 18 :=
  mixed_dimension_of_queries directData 176 3 18
    mixed_representative_code176 mixed_gram_dimension003

theorem mixed_shape_code176 :
    directData.mixedMaps[176]!.representative < 5 ∧
      directData.mixedMaps[176]!.signs.size = directData.mixedMaps[176]!.pairNumbers.size ∧
      directData.mixedMaps[176]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 176).dimension := by
  apply mixed_shape_of_queries directData 176 3 18
    mixed_representative_code176 (by decide)
  · rw [mixed_signs_code176]
    decide
  · rw [mixed_numbers_code176]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers177 : Array Nat := #[251, 1595, 1697, 1664, 1630, 1445, 1138, 1926, 2061]
def holoSigns177 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code177 :
    (directData.holoMaps[177]!.representative,
      directData.holoMaps[177]!.pairNumbers,
      directData.holoMaps[177]!.signs) =
        (3,holoNumbers177,holoSigns177) := by
  exact projection_of_list_query directData.holoMaps 177
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers177,holoSigns177) (by decide +kernel)

theorem holo_representative_code177 : directData.holoMaps[177]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers177 holoSigns177 holo_map_data_code177

theorem holo_numbers_code177 : directData.holoMaps[177]!.pairNumbers = holoNumbers177 :=
  map_numbers_of_tuple _ 3 holoNumbers177 holoSigns177 holo_map_data_code177

theorem holo_signs_code177 : directData.holoMaps[177]!.signs = holoSigns177 :=
  map_signs_of_tuple _ 3 holoNumbers177 holoSigns177 holo_map_data_code177

theorem holo_dimension_code177 :
    ((holoCoordinates directData).gram 177).dimension = 9 :=
  holo_dimension_of_queries directData 177 3 9
    holo_representative_code177 holo_gram_dimension003

theorem holo_shape_code177 :
    directData.holoMaps[177]!.representative < 5 ∧
      directData.holoMaps[177]!.signs.size = directData.holoMaps[177]!.pairNumbers.size ∧
      directData.holoMaps[177]!.pairNumbers.size =
        ((holoCoordinates directData).gram 177).dimension := by
  apply holo_shape_of_queries directData 177 3 9
    holo_representative_code177 (by decide)
  · rw [holo_signs_code177]
    decide
  · rw [holo_numbers_code177]
    decide
  · exact holo_gram_dimension003

def mixedNumbers177 : Array Nat := #[257, 2060, 2258, 2192, 2126, 1796, 1328, 3182, 3380, 3314, 3248, 3755, 3704, 3644, 2746, 3142, 4066, 4462]
def mixedSigns177 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code177 :
    (directData.mixedMaps[177]!.representative,
      directData.mixedMaps[177]!.pairNumbers,
      directData.mixedMaps[177]!.signs) =
        (3,mixedNumbers177,mixedSigns177) := by
  exact projection_of_list_query directData.mixedMaps 177
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers177,mixedSigns177) (by decide +kernel)

theorem mixed_representative_code177 : directData.mixedMaps[177]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers177 mixedSigns177 mixed_map_data_code177

theorem mixed_numbers_code177 : directData.mixedMaps[177]!.pairNumbers = mixedNumbers177 :=
  map_numbers_of_tuple _ 3 mixedNumbers177 mixedSigns177 mixed_map_data_code177

theorem mixed_signs_code177 : directData.mixedMaps[177]!.signs = mixedSigns177 :=
  map_signs_of_tuple _ 3 mixedNumbers177 mixedSigns177 mixed_map_data_code177

theorem mixed_dimension_code177 :
    ((mixedCoordinates directData).gram 177).dimension = 18 :=
  mixed_dimension_of_queries directData 177 3 18
    mixed_representative_code177 mixed_gram_dimension003

theorem mixed_shape_code177 :
    directData.mixedMaps[177]!.representative < 5 ∧
      directData.mixedMaps[177]!.signs.size = directData.mixedMaps[177]!.pairNumbers.size ∧
      directData.mixedMaps[177]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 177).dimension := by
  apply mixed_shape_of_queries directData 177 3 18
    mixed_representative_code177 (by decide)
  · rw [mixed_signs_code177]
    decide
  · rw [mixed_numbers_code177]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers178 : Array Nat := #[260, 1325, 1448, 1408, 1367, 1149, 1714, 2030, 1915]
def holoSigns178 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code178 :
    (directData.holoMaps[178]!.representative,
      directData.holoMaps[178]!.pairNumbers,
      directData.holoMaps[178]!.signs) =
        (3,holoNumbers178,holoSigns178) := by
  exact projection_of_list_query directData.holoMaps 178
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers178,holoSigns178) (by decide +kernel)

theorem holo_representative_code178 : directData.holoMaps[178]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers178 holoSigns178 holo_map_data_code178

theorem holo_numbers_code178 : directData.holoMaps[178]!.pairNumbers = holoNumbers178 :=
  map_numbers_of_tuple _ 3 holoNumbers178 holoSigns178 holo_map_data_code178

theorem holo_signs_code178 : directData.holoMaps[178]!.signs = holoSigns178 :=
  map_signs_of_tuple _ 3 holoNumbers178 holoSigns178 holo_map_data_code178

theorem holo_dimension_code178 :
    ((holoCoordinates directData).gram 178).dimension = 9 :=
  holo_dimension_of_queries directData 178 3 9
    holo_representative_code178 holo_gram_dimension003

theorem holo_shape_code178 :
    directData.holoMaps[178]!.representative < 5 ∧
      directData.holoMaps[178]!.signs.size = directData.holoMaps[178]!.pairNumbers.size ∧
      directData.holoMaps[178]!.pairNumbers.size =
        ((holoCoordinates directData).gram 178).dimension := by
  apply holo_shape_of_queries directData 178 3 9
    holo_representative_code178 (by decide)
  · rw [holo_signs_code178]
    decide
  · rw [holo_numbers_code178]
    decide
  · exact holo_gram_dimension003

def mixedNumbers178 : Array Nat := #[266, 1601, 1799, 1733, 1667, 1339, 2275, 3845, 4043, 3977, 3911, 4358, 4321, 4441, 3395, 3725, 2735, 3065]
def mixedSigns178 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code178 :
    (directData.mixedMaps[178]!.representative,
      directData.mixedMaps[178]!.pairNumbers,
      directData.mixedMaps[178]!.signs) =
        (3,mixedNumbers178,mixedSigns178) := by
  exact projection_of_list_query directData.mixedMaps 178
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers178,mixedSigns178) (by decide +kernel)

theorem mixed_representative_code178 : directData.mixedMaps[178]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers178 mixedSigns178 mixed_map_data_code178

theorem mixed_numbers_code178 : directData.mixedMaps[178]!.pairNumbers = mixedNumbers178 :=
  map_numbers_of_tuple _ 3 mixedNumbers178 mixedSigns178 mixed_map_data_code178

theorem mixed_signs_code178 : directData.mixedMaps[178]!.signs = mixedSigns178 :=
  map_signs_of_tuple _ 3 mixedNumbers178 mixedSigns178 mixed_map_data_code178

theorem mixed_dimension_code178 :
    ((mixedCoordinates directData).gram 178).dimension = 18 :=
  mixed_dimension_of_queries directData 178 3 18
    mixed_representative_code178 mixed_gram_dimension003

theorem mixed_shape_code178 :
    directData.mixedMaps[178]!.representative < 5 ∧
      directData.mixedMaps[178]!.signs.size = directData.mixedMaps[178]!.pairNumbers.size ∧
      directData.mixedMaps[178]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 178).dimension := by
  apply mixed_shape_of_queries directData 178 3 18
    mixed_representative_code178 (by decide)
  · rw [mixed_signs_code178]
    decide
  · rw [mixed_numbers_code178]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers179 : Array Nat := #[250, 1315, 1438, 1398, 1357, 1139, 1704, 1925, 2040]
def holoSigns179 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code179 :
    (directData.holoMaps[179]!.representative,
      directData.holoMaps[179]!.pairNumbers,
      directData.holoMaps[179]!.signs) =
        (3,holoNumbers179,holoSigns179) := by
  exact projection_of_list_query directData.holoMaps 179
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers179,holoSigns179) (by decide +kernel)

theorem holo_representative_code179 : directData.holoMaps[179]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers179 holoSigns179 holo_map_data_code179

theorem holo_numbers_code179 : directData.holoMaps[179]!.pairNumbers = holoNumbers179 :=
  map_numbers_of_tuple _ 3 holoNumbers179 holoSigns179 holo_map_data_code179

theorem holo_signs_code179 : directData.holoMaps[179]!.signs = holoSigns179 :=
  map_signs_of_tuple _ 3 holoNumbers179 holoSigns179 holo_map_data_code179

theorem holo_dimension_code179 :
    ((holoCoordinates directData).gram 179).dimension = 9 :=
  holo_dimension_of_queries directData 179 3 9
    holo_representative_code179 holo_gram_dimension003

theorem holo_shape_code179 :
    directData.holoMaps[179]!.representative < 5 ∧
      directData.holoMaps[179]!.signs.size = directData.holoMaps[179]!.pairNumbers.size ∧
      directData.holoMaps[179]!.pairNumbers.size =
        ((holoCoordinates directData).gram 179).dimension := by
  apply holo_shape_of_queries directData 179 3 9
    holo_representative_code179 (by decide)
  · rw [holo_signs_code179]
    decide
  · rw [holo_numbers_code179]
    decide
  · exact holo_gram_dimension003

def mixedNumbers179 : Array Nat := #[256, 1591, 1789, 1723, 1657, 1329, 2265, 3175, 3373, 3307, 3241, 3688, 3651, 3771, 2745, 3075, 4065, 4395]
def mixedSigns179 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code179 :
    (directData.mixedMaps[179]!.representative,
      directData.mixedMaps[179]!.pairNumbers,
      directData.mixedMaps[179]!.signs) =
        (3,mixedNumbers179,mixedSigns179) := by
  exact projection_of_list_query directData.mixedMaps 179
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers179,mixedSigns179) (by decide +kernel)

theorem mixed_representative_code179 : directData.mixedMaps[179]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers179 mixedSigns179 mixed_map_data_code179

theorem mixed_numbers_code179 : directData.mixedMaps[179]!.pairNumbers = mixedNumbers179 :=
  map_numbers_of_tuple _ 3 mixedNumbers179 mixedSigns179 mixed_map_data_code179

theorem mixed_signs_code179 : directData.mixedMaps[179]!.signs = mixedSigns179 :=
  map_signs_of_tuple _ 3 mixedNumbers179 mixedSigns179 mixed_map_data_code179

theorem mixed_dimension_code179 :
    ((mixedCoordinates directData).gram 179).dimension = 18 :=
  mixed_dimension_of_queries directData 179 3 18
    mixed_representative_code179 mixed_gram_dimension003

theorem mixed_shape_code179 :
    directData.mixedMaps[179]!.representative < 5 ∧
      directData.mixedMaps[179]!.signs.size = directData.mixedMaps[179]!.pairNumbers.size ∧
      directData.mixedMaps[179]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 179).dimension := by
  apply mixed_shape_of_queries directData 179 3 18
    mixed_representative_code179 (by decide)
  · rw [mixed_signs_code179]
    decide
  · rw [mixed_numbers_code179]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers180 : Array Nat := #[507, 1711, 1743]
def holoSigns180 : Array Int := #[1, 1, 1]

theorem holo_map_data_code180 :
    (directData.holoMaps[180]!.representative,
      directData.holoMaps[180]!.pairNumbers,
      directData.holoMaps[180]!.signs) =
        (4,holoNumbers180,holoSigns180) := by
  exact projection_of_list_query directData.holoMaps 180
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers180,holoSigns180) (by decide +kernel)

theorem holo_representative_code180 : directData.holoMaps[180]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers180 holoSigns180 holo_map_data_code180

theorem holo_numbers_code180 : directData.holoMaps[180]!.pairNumbers = holoNumbers180 :=
  map_numbers_of_tuple _ 4 holoNumbers180 holoSigns180 holo_map_data_code180

theorem holo_signs_code180 : directData.holoMaps[180]!.signs = holoSigns180 :=
  map_signs_of_tuple _ 4 holoNumbers180 holoSigns180 holo_map_data_code180

theorem holo_dimension_code180 :
    ((holoCoordinates directData).gram 180).dimension = 3 :=
  holo_dimension_of_queries directData 180 4 3
    holo_representative_code180 holo_gram_dimension004

theorem holo_shape_code180 :
    directData.holoMaps[180]!.representative < 5 ∧
      directData.holoMaps[180]!.signs.size = directData.holoMaps[180]!.pairNumbers.size ∧
      directData.holoMaps[180]!.pairNumbers.size =
        ((holoCoordinates directData).gram 180).dimension := by
  apply holo_shape_of_queries directData 180 4 3
    holo_representative_code180 (by decide)
  · rw [holo_signs_code180]
    decide
  · rw [holo_numbers_code180]
    decide
  · exact holo_gram_dimension004

def mixedNumbers180 : Array Nat := #[535, 2272, 2338, 4054, 4120, 4429]
def mixedSigns180 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code180 :
    (directData.mixedMaps[180]!.representative,
      directData.mixedMaps[180]!.pairNumbers,
      directData.mixedMaps[180]!.signs) =
        (4,mixedNumbers180,mixedSigns180) := by
  exact projection_of_list_query directData.mixedMaps 180
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers180,mixedSigns180) (by decide +kernel)

theorem mixed_representative_code180 : directData.mixedMaps[180]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers180 mixedSigns180 mixed_map_data_code180

theorem mixed_numbers_code180 : directData.mixedMaps[180]!.pairNumbers = mixedNumbers180 :=
  map_numbers_of_tuple _ 4 mixedNumbers180 mixedSigns180 mixed_map_data_code180

theorem mixed_signs_code180 : directData.mixedMaps[180]!.signs = mixedSigns180 :=
  map_signs_of_tuple _ 4 mixedNumbers180 mixedSigns180 mixed_map_data_code180

theorem mixed_dimension_code180 :
    ((mixedCoordinates directData).gram 180).dimension = 6 :=
  mixed_dimension_of_queries directData 180 4 6
    mixed_representative_code180 mixed_gram_dimension004

theorem mixed_shape_code180 :
    directData.mixedMaps[180]!.representative < 5 ∧
      directData.mixedMaps[180]!.signs.size = directData.mixedMaps[180]!.pairNumbers.size ∧
      directData.mixedMaps[180]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 180).dimension := by
  apply mixed_shape_of_queries directData 180 4 6
    mixed_representative_code180 (by decide)
  · rw [mixed_signs_code180]
    decide
  · rw [mixed_numbers_code180]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers181 : Array Nat := #[497, 1701, 1733]
def holoSigns181 : Array Int := #[1, 1, 1]

theorem holo_map_data_code181 :
    (directData.holoMaps[181]!.representative,
      directData.holoMaps[181]!.pairNumbers,
      directData.holoMaps[181]!.signs) =
        (4,holoNumbers181,holoSigns181) := by
  exact projection_of_list_query directData.holoMaps 181
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers181,holoSigns181) (by decide +kernel)

theorem holo_representative_code181 : directData.holoMaps[181]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers181 holoSigns181 holo_map_data_code181

theorem holo_numbers_code181 : directData.holoMaps[181]!.pairNumbers = holoNumbers181 :=
  map_numbers_of_tuple _ 4 holoNumbers181 holoSigns181 holo_map_data_code181

theorem holo_signs_code181 : directData.holoMaps[181]!.signs = holoSigns181 :=
  map_signs_of_tuple _ 4 holoNumbers181 holoSigns181 holo_map_data_code181

theorem holo_dimension_code181 :
    ((holoCoordinates directData).gram 181).dimension = 3 :=
  holo_dimension_of_queries directData 181 4 3
    holo_representative_code181 holo_gram_dimension004

theorem holo_shape_code181 :
    directData.holoMaps[181]!.representative < 5 ∧
      directData.holoMaps[181]!.signs.size = directData.holoMaps[181]!.pairNumbers.size ∧
      directData.holoMaps[181]!.pairNumbers.size =
        ((holoCoordinates directData).gram 181).dimension := by
  apply holo_shape_of_queries directData 181 4 3
    holo_representative_code181 (by decide)
  · rw [holo_signs_code181]
    decide
  · rw [holo_numbers_code181]
    decide
  · exact holo_gram_dimension004

def mixedNumbers181 : Array Nat := #[525, 2262, 2328, 3384, 3450, 3759]
def mixedSigns181 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code181 :
    (directData.mixedMaps[181]!.representative,
      directData.mixedMaps[181]!.pairNumbers,
      directData.mixedMaps[181]!.signs) =
        (4,mixedNumbers181,mixedSigns181) := by
  exact projection_of_list_query directData.mixedMaps 181
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers181,mixedSigns181) (by decide +kernel)

theorem mixed_representative_code181 : directData.mixedMaps[181]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers181 mixedSigns181 mixed_map_data_code181

theorem mixed_numbers_code181 : directData.mixedMaps[181]!.pairNumbers = mixedNumbers181 :=
  map_numbers_of_tuple _ 4 mixedNumbers181 mixedSigns181 mixed_map_data_code181

theorem mixed_signs_code181 : directData.mixedMaps[181]!.signs = mixedSigns181 :=
  map_signs_of_tuple _ 4 mixedNumbers181 mixedSigns181 mixed_map_data_code181

theorem mixed_dimension_code181 :
    ((mixedCoordinates directData).gram 181).dimension = 6 :=
  mixed_dimension_of_queries directData 181 4 6
    mixed_representative_code181 mixed_gram_dimension004

theorem mixed_shape_code181 :
    directData.mixedMaps[181]!.representative < 5 ∧
      directData.mixedMaps[181]!.signs.size = directData.mixedMaps[181]!.pairNumbers.size ∧
      directData.mixedMaps[181]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 181).dimension := by
  apply mixed_shape_of_queries directData 181 4 6
    mixed_representative_code181 (by decide)
  · rw [mixed_signs_code181]
    decide
  · rw [mixed_numbers_code181]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers182 : Array Nat := #[506, 1452, 1491]
def holoSigns182 : Array Int := #[1, 1, 1]

theorem holo_map_data_code182 :
    (directData.holoMaps[182]!.representative,
      directData.holoMaps[182]!.pairNumbers,
      directData.holoMaps[182]!.signs) =
        (4,holoNumbers182,holoSigns182) := by
  exact projection_of_list_query directData.holoMaps 182
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers182,holoSigns182) (by decide +kernel)

theorem holo_representative_code182 : directData.holoMaps[182]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers182 holoSigns182 holo_map_data_code182

theorem holo_numbers_code182 : directData.holoMaps[182]!.pairNumbers = holoNumbers182 :=
  map_numbers_of_tuple _ 4 holoNumbers182 holoSigns182 holo_map_data_code182

theorem holo_signs_code182 : directData.holoMaps[182]!.signs = holoSigns182 :=
  map_signs_of_tuple _ 4 holoNumbers182 holoSigns182 holo_map_data_code182

theorem holo_dimension_code182 :
    ((holoCoordinates directData).gram 182).dimension = 3 :=
  holo_dimension_of_queries directData 182 4 3
    holo_representative_code182 holo_gram_dimension004

theorem holo_shape_code182 :
    directData.holoMaps[182]!.representative < 5 ∧
      directData.holoMaps[182]!.signs.size = directData.holoMaps[182]!.pairNumbers.size ∧
      directData.holoMaps[182]!.pairNumbers.size =
        ((holoCoordinates directData).gram 182).dimension := by
  apply holo_shape_of_queries directData 182 4 3
    holo_representative_code182 (by decide)
  · rw [holo_signs_code182]
    decide
  · rw [holo_numbers_code182]
    decide
  · exact holo_gram_dimension004

def mixedNumbers182 : Array Nat := #[534, 1803, 1869, 4047, 4113, 4362]
def mixedSigns182 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code182 :
    (directData.mixedMaps[182]!.representative,
      directData.mixedMaps[182]!.pairNumbers,
      directData.mixedMaps[182]!.signs) =
        (4,mixedNumbers182,mixedSigns182) := by
  exact projection_of_list_query directData.mixedMaps 182
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers182,mixedSigns182) (by decide +kernel)

theorem mixed_representative_code182 : directData.mixedMaps[182]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers182 mixedSigns182 mixed_map_data_code182

theorem mixed_numbers_code182 : directData.mixedMaps[182]!.pairNumbers = mixedNumbers182 :=
  map_numbers_of_tuple _ 4 mixedNumbers182 mixedSigns182 mixed_map_data_code182

theorem mixed_signs_code182 : directData.mixedMaps[182]!.signs = mixedSigns182 :=
  map_signs_of_tuple _ 4 mixedNumbers182 mixedSigns182 mixed_map_data_code182

theorem mixed_dimension_code182 :
    ((mixedCoordinates directData).gram 182).dimension = 6 :=
  mixed_dimension_of_queries directData 182 4 6
    mixed_representative_code182 mixed_gram_dimension004

theorem mixed_shape_code182 :
    directData.mixedMaps[182]!.representative < 5 ∧
      directData.mixedMaps[182]!.signs.size = directData.mixedMaps[182]!.pairNumbers.size ∧
      directData.mixedMaps[182]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 182).dimension := by
  apply mixed_shape_of_queries directData 182 4 6
    mixed_representative_code182 (by decide)
  · rw [mixed_signs_code182]
    decide
  · rw [mixed_numbers_code182]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers183 : Array Nat := #[496, 1442, 1481]
def holoSigns183 : Array Int := #[1, 1, 1]

theorem holo_map_data_code183 :
    (directData.holoMaps[183]!.representative,
      directData.holoMaps[183]!.pairNumbers,
      directData.holoMaps[183]!.signs) =
        (4,holoNumbers183,holoSigns183) := by
  exact projection_of_list_query directData.holoMaps 183
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers183,holoSigns183) (by decide +kernel)

theorem holo_representative_code183 : directData.holoMaps[183]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers183 holoSigns183 holo_map_data_code183

theorem holo_numbers_code183 : directData.holoMaps[183]!.pairNumbers = holoNumbers183 :=
  map_numbers_of_tuple _ 4 holoNumbers183 holoSigns183 holo_map_data_code183

theorem holo_signs_code183 : directData.holoMaps[183]!.signs = holoSigns183 :=
  map_signs_of_tuple _ 4 holoNumbers183 holoSigns183 holo_map_data_code183

theorem holo_dimension_code183 :
    ((holoCoordinates directData).gram 183).dimension = 3 :=
  holo_dimension_of_queries directData 183 4 3
    holo_representative_code183 holo_gram_dimension004

theorem holo_shape_code183 :
    directData.holoMaps[183]!.representative < 5 ∧
      directData.holoMaps[183]!.signs.size = directData.holoMaps[183]!.pairNumbers.size ∧
      directData.holoMaps[183]!.pairNumbers.size =
        ((holoCoordinates directData).gram 183).dimension := by
  apply holo_shape_of_queries directData 183 4 3
    holo_representative_code183 (by decide)
  · rw [holo_signs_code183]
    decide
  · rw [holo_numbers_code183]
    decide
  · exact holo_gram_dimension004

def mixedNumbers183 : Array Nat := #[524, 1793, 1859, 3377, 3443, 3692]
def mixedSigns183 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code183 :
    (directData.mixedMaps[183]!.representative,
      directData.mixedMaps[183]!.pairNumbers,
      directData.mixedMaps[183]!.signs) =
        (4,mixedNumbers183,mixedSigns183) := by
  exact projection_of_list_query directData.mixedMaps 183
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers183,mixedSigns183) (by decide +kernel)

theorem mixed_representative_code183 : directData.mixedMaps[183]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers183 mixedSigns183 mixed_map_data_code183

theorem mixed_numbers_code183 : directData.mixedMaps[183]!.pairNumbers = mixedNumbers183 :=
  map_numbers_of_tuple _ 4 mixedNumbers183 mixedSigns183 mixed_map_data_code183

theorem mixed_signs_code183 : directData.mixedMaps[183]!.signs = mixedSigns183 :=
  map_signs_of_tuple _ 4 mixedNumbers183 mixedSigns183 mixed_map_data_code183

theorem mixed_dimension_code183 :
    ((mixedCoordinates directData).gram 183).dimension = 6 :=
  mixed_dimension_of_queries directData 183 4 6
    mixed_representative_code183 mixed_gram_dimension004

theorem mixed_shape_code183 :
    directData.mixedMaps[183]!.representative < 5 ∧
      directData.mixedMaps[183]!.signs.size = directData.mixedMaps[183]!.pairNumbers.size ∧
      directData.mixedMaps[183]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 183).dimension := by
  apply mixed_shape_of_queries directData 183 4 6
    mixed_representative_code183 (by decide)
  · rw [mixed_signs_code183]
    decide
  · rw [mixed_numbers_code183]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers184 : Array Nat := #[197, 1604, 1673, 1641, 1708, 1414, 1100, 2050, 1889]
def holoSigns184 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code184 :
    (directData.holoMaps[184]!.representative,
      directData.holoMaps[184]!.pairNumbers,
      directData.holoMaps[184]!.signs) =
        (3,holoNumbers184,holoSigns184) := by
  exact projection_of_list_query directData.holoMaps 184
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers184,holoSigns184) (by decide +kernel)

theorem holo_representative_code184 : directData.holoMaps[184]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers184 holoSigns184 holo_map_data_code184

theorem holo_numbers_code184 : directData.holoMaps[184]!.pairNumbers = holoNumbers184 :=
  map_numbers_of_tuple _ 3 holoNumbers184 holoSigns184 holo_map_data_code184

theorem holo_signs_code184 : directData.holoMaps[184]!.signs = holoSigns184 :=
  map_signs_of_tuple _ 3 holoNumbers184 holoSigns184 holo_map_data_code184

theorem holo_dimension_code184 :
    ((holoCoordinates directData).gram 184).dimension = 9 :=
  holo_dimension_of_queries directData 184 3 9
    holo_representative_code184 holo_gram_dimension003

theorem holo_shape_code184 :
    directData.holoMaps[184]!.representative < 5 ∧
      directData.holoMaps[184]!.signs.size = directData.holoMaps[184]!.pairNumbers.size ∧
      directData.holoMaps[184]!.pairNumbers.size =
        ((holoCoordinates directData).gram 184).dimension := by
  apply holo_shape_of_queries directData 184 3 9
    holo_representative_code184 (by decide)
  · rw [holo_signs_code184]
    decide
  · rw [holo_numbers_code184]
    decide
  · exact holo_gram_dimension003

def mixedNumbers184 : Array Nat := #[200, 2069, 2201, 2137, 2269, 1739, 1271, 3851, 3983, 3919, 4051, 4424, 4373, 4313, 3329, 3791, 2669, 3131]
def mixedSigns184 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code184 :
    (directData.mixedMaps[184]!.representative,
      directData.mixedMaps[184]!.pairNumbers,
      directData.mixedMaps[184]!.signs) =
        (3,mixedNumbers184,mixedSigns184) := by
  exact projection_of_list_query directData.mixedMaps 184
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers184,mixedSigns184) (by decide +kernel)

theorem mixed_representative_code184 : directData.mixedMaps[184]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers184 mixedSigns184 mixed_map_data_code184

theorem mixed_numbers_code184 : directData.mixedMaps[184]!.pairNumbers = mixedNumbers184 :=
  map_numbers_of_tuple _ 3 mixedNumbers184 mixedSigns184 mixed_map_data_code184

theorem mixed_signs_code184 : directData.mixedMaps[184]!.signs = mixedSigns184 :=
  map_signs_of_tuple _ 3 mixedNumbers184 mixedSigns184 mixed_map_data_code184

theorem mixed_dimension_code184 :
    ((mixedCoordinates directData).gram 184).dimension = 18 :=
  mixed_dimension_of_queries directData 184 3 18
    mixed_representative_code184 mixed_gram_dimension003

theorem mixed_shape_code184 :
    directData.mixedMaps[184]!.representative < 5 ∧
      directData.mixedMaps[184]!.signs.size = directData.mixedMaps[184]!.pairNumbers.size ∧
      directData.mixedMaps[184]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 184).dimension := by
  apply mixed_shape_of_queries directData 184 3 18
    mixed_representative_code184 (by decide)
  · rw [mixed_signs_code184]
    decide
  · rw [mixed_numbers_code184]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers185 : Array Nat := #[187, 1594, 1663, 1631, 1698, 1404, 1090, 1899, 2060]
def holoSigns185 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code185 :
    (directData.holoMaps[185]!.representative,
      directData.holoMaps[185]!.pairNumbers,
      directData.holoMaps[185]!.signs) =
        (3,holoNumbers185,holoSigns185) := by
  exact projection_of_list_query directData.holoMaps 185
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers185,holoSigns185) (by decide +kernel)

theorem holo_representative_code185 : directData.holoMaps[185]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers185 holoSigns185 holo_map_data_code185

theorem holo_numbers_code185 : directData.holoMaps[185]!.pairNumbers = holoNumbers185 :=
  map_numbers_of_tuple _ 3 holoNumbers185 holoSigns185 holo_map_data_code185

theorem holo_signs_code185 : directData.holoMaps[185]!.signs = holoSigns185 :=
  map_signs_of_tuple _ 3 holoNumbers185 holoSigns185 holo_map_data_code185

theorem holo_dimension_code185 :
    ((holoCoordinates directData).gram 185).dimension = 9 :=
  holo_dimension_of_queries directData 185 3 9
    holo_representative_code185 holo_gram_dimension003

theorem holo_shape_code185 :
    directData.holoMaps[185]!.representative < 5 ∧
      directData.holoMaps[185]!.signs.size = directData.holoMaps[185]!.pairNumbers.size ∧
      directData.holoMaps[185]!.pairNumbers.size =
        ((holoCoordinates directData).gram 185).dimension := by
  apply holo_shape_of_queries directData 185 3 9
    holo_representative_code185 (by decide)
  · rw [holo_signs_code185]
    decide
  · rw [holo_numbers_code185]
    decide
  · exact holo_gram_dimension003

def mixedNumbers185 : Array Nat := #[190, 2059, 2191, 2127, 2259, 1729, 1261, 3181, 3313, 3249, 3381, 3754, 3703, 3643, 2679, 3141, 3999, 4461]
def mixedSigns185 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code185 :
    (directData.mixedMaps[185]!.representative,
      directData.mixedMaps[185]!.pairNumbers,
      directData.mixedMaps[185]!.signs) =
        (3,mixedNumbers185,mixedSigns185) := by
  exact projection_of_list_query directData.mixedMaps 185
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers185,mixedSigns185) (by decide +kernel)

theorem mixed_representative_code185 : directData.mixedMaps[185]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers185 mixedSigns185 mixed_map_data_code185

theorem mixed_numbers_code185 : directData.mixedMaps[185]!.pairNumbers = mixedNumbers185 :=
  map_numbers_of_tuple _ 3 mixedNumbers185 mixedSigns185 mixed_map_data_code185

theorem mixed_signs_code185 : directData.mixedMaps[185]!.signs = mixedSigns185 :=
  map_signs_of_tuple _ 3 mixedNumbers185 mixedSigns185 mixed_map_data_code185

theorem mixed_dimension_code185 :
    ((mixedCoordinates directData).gram 185).dimension = 18 :=
  mixed_dimension_of_queries directData 185 3 18
    mixed_representative_code185 mixed_gram_dimension003

theorem mixed_shape_code185 :
    directData.mixedMaps[185]!.representative < 5 ∧
      directData.mixedMaps[185]!.signs.size = directData.mixedMaps[185]!.pairNumbers.size ∧
      directData.mixedMaps[185]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 185).dimension := by
  apply mixed_shape_of_queries directData 185 3 18
    mixed_representative_code185 (by decide)
  · rw [mixed_signs_code185]
    decide
  · rw [mixed_numbers_code185]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers186 : Array Nat := #[196, 1324, 1407, 1368, 1449, 1101, 1680, 2029, 1888]
def holoSigns186 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code186 :
    (directData.holoMaps[186]!.representative,
      directData.holoMaps[186]!.pairNumbers,
      directData.holoMaps[186]!.signs) =
        (3,holoNumbers186,holoSigns186) := by
  exact projection_of_list_query directData.holoMaps 186
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers186,holoSigns186) (by decide +kernel)

theorem holo_representative_code186 : directData.holoMaps[186]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers186 holoSigns186 holo_map_data_code186

theorem holo_numbers_code186 : directData.holoMaps[186]!.pairNumbers = holoNumbers186 :=
  map_numbers_of_tuple _ 3 holoNumbers186 holoSigns186 holo_map_data_code186

theorem holo_signs_code186 : directData.holoMaps[186]!.signs = holoSigns186 :=
  map_signs_of_tuple _ 3 holoNumbers186 holoSigns186 holo_map_data_code186

theorem holo_dimension_code186 :
    ((holoCoordinates directData).gram 186).dimension = 9 :=
  holo_dimension_of_queries directData 186 3 9
    holo_representative_code186 holo_gram_dimension003

theorem holo_shape_code186 :
    directData.holoMaps[186]!.representative < 5 ∧
      directData.holoMaps[186]!.signs.size = directData.holoMaps[186]!.pairNumbers.size ∧
      directData.holoMaps[186]!.pairNumbers.size =
        ((holoCoordinates directData).gram 186).dimension := by
  apply holo_shape_of_queries directData 186 3 9
    holo_representative_code186 (by decide)
  · rw [holo_signs_code186]
    decide
  · rw [holo_numbers_code186]
    decide
  · exact holo_gram_dimension003

def mixedNumbers186 : Array Nat := #[199, 1600, 1732, 1668, 1800, 1272, 2208, 3844, 3976, 3912, 4044, 4357, 4320, 4440, 3328, 3724, 2668, 3064]
def mixedSigns186 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code186 :
    (directData.mixedMaps[186]!.representative,
      directData.mixedMaps[186]!.pairNumbers,
      directData.mixedMaps[186]!.signs) =
        (3,mixedNumbers186,mixedSigns186) := by
  exact projection_of_list_query directData.mixedMaps 186
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers186,mixedSigns186) (by decide +kernel)

theorem mixed_representative_code186 : directData.mixedMaps[186]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers186 mixedSigns186 mixed_map_data_code186

theorem mixed_numbers_code186 : directData.mixedMaps[186]!.pairNumbers = mixedNumbers186 :=
  map_numbers_of_tuple _ 3 mixedNumbers186 mixedSigns186 mixed_map_data_code186

theorem mixed_signs_code186 : directData.mixedMaps[186]!.signs = mixedSigns186 :=
  map_signs_of_tuple _ 3 mixedNumbers186 mixedSigns186 mixed_map_data_code186

theorem mixed_dimension_code186 :
    ((mixedCoordinates directData).gram 186).dimension = 18 :=
  mixed_dimension_of_queries directData 186 3 18
    mixed_representative_code186 mixed_gram_dimension003

theorem mixed_shape_code186 :
    directData.mixedMaps[186]!.representative < 5 ∧
      directData.mixedMaps[186]!.signs.size = directData.mixedMaps[186]!.pairNumbers.size ∧
      directData.mixedMaps[186]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 186).dimension := by
  apply mixed_shape_of_queries directData 186 3 18
    mixed_representative_code186 (by decide)
  · rw [mixed_signs_code186]
    decide
  · rw [mixed_numbers_code186]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes176Data
