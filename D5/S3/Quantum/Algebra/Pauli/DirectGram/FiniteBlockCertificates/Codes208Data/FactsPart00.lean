/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/FactsPart00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208Data/FactsPart00.holo_map_data_code208
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes000Data.GramDimensions
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CachedCodeQueries

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers208 : Array Nat := #[258, 786, 942, 891, 839, 732, 503, 1985, 1913]
def holoSigns208 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code208 :
    (directData.holoMaps[208]!.representative,
      directData.holoMaps[208]!.pairNumbers,
      directData.holoMaps[208]!.signs) =
        (3,holoNumbers208,holoSigns208) := by
  exact projection_of_list_query directData.holoMaps 208
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers208,holoSigns208) (by decide +kernel)

theorem holo_representative_code208 : directData.holoMaps[208]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers208 holoSigns208 holo_map_data_code208

theorem holo_numbers_code208 : directData.holoMaps[208]!.pairNumbers = holoNumbers208 :=
  map_numbers_of_tuple _ 3 holoNumbers208 holoSigns208 holo_map_data_code208

theorem holo_signs_code208 : directData.holoMaps[208]!.signs = holoSigns208 :=
  map_signs_of_tuple _ 3 holoNumbers208 holoSigns208 holo_map_data_code208

theorem holo_dimension_code208 :
    ((holoCoordinates directData).gram 208).dimension = 9 :=
  holo_dimension_of_queries directData 208 3 9
    holo_representative_code208 holo_gram_dimension003

theorem holo_shape_code208 :
    directData.holoMaps[208]!.representative < 5 ∧
      directData.holoMaps[208]!.signs.size = directData.holoMaps[208]!.pairNumbers.size ∧
      directData.holoMaps[208]!.pairNumbers.size =
        ((holoCoordinates directData).gram 208).dimension := by
  apply holo_shape_of_queries directData 208 3 9
    holo_representative_code208 (by decide)
  · rw [holo_signs_code208]
    decide
  · rw [holo_numbers_code208]
    decide
  · exact holo_gram_dimension003

def mixedNumbers208 : Array Nat := #[264, 864, 1062, 996, 930, 798, 531, 3834, 4032, 3966, 3900, 4224, 4161, 4098, 3393, 3591, 2733, 2931]
def mixedSigns208 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code208 :
    (directData.mixedMaps[208]!.representative,
      directData.mixedMaps[208]!.pairNumbers,
      directData.mixedMaps[208]!.signs) =
        (3,mixedNumbers208,mixedSigns208) := by
  exact projection_of_list_query directData.mixedMaps 208
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers208,mixedSigns208) (by decide +kernel)

theorem mixed_representative_code208 : directData.mixedMaps[208]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers208 mixedSigns208 mixed_map_data_code208

theorem mixed_numbers_code208 : directData.mixedMaps[208]!.pairNumbers = mixedNumbers208 :=
  map_numbers_of_tuple _ 3 mixedNumbers208 mixedSigns208 mixed_map_data_code208

theorem mixed_signs_code208 : directData.mixedMaps[208]!.signs = mixedSigns208 :=
  map_signs_of_tuple _ 3 mixedNumbers208 mixedSigns208 mixed_map_data_code208

theorem mixed_dimension_code208 :
    ((mixedCoordinates directData).gram 208).dimension = 18 :=
  mixed_dimension_of_queries directData 208 3 18
    mixed_representative_code208 mixed_gram_dimension003

theorem mixed_shape_code208 :
    directData.mixedMaps[208]!.representative < 5 ∧
      directData.mixedMaps[208]!.signs.size = directData.mixedMaps[208]!.pairNumbers.size ∧
      directData.mixedMaps[208]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 208).dimension := by
  apply mixed_shape_of_queries directData 208 3 18
    mixed_representative_code208 (by decide)
  · rw [mixed_signs_code208]
    decide
  · rw [mixed_numbers_code208]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers209 : Array Nat := #[248, 776, 932, 881, 829, 722, 493, 1923, 1995]
def holoSigns209 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code209 :
    (directData.holoMaps[209]!.representative,
      directData.holoMaps[209]!.pairNumbers,
      directData.holoMaps[209]!.signs) =
        (3,holoNumbers209,holoSigns209) := by
  exact projection_of_list_query directData.holoMaps 209
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers209,holoSigns209) (by decide +kernel)

theorem holo_representative_code209 : directData.holoMaps[209]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers209 holoSigns209 holo_map_data_code209

theorem holo_numbers_code209 : directData.holoMaps[209]!.pairNumbers = holoNumbers209 :=
  map_numbers_of_tuple _ 3 holoNumbers209 holoSigns209 holo_map_data_code209

theorem holo_signs_code209 : directData.holoMaps[209]!.signs = holoSigns209 :=
  map_signs_of_tuple _ 3 holoNumbers209 holoSigns209 holo_map_data_code209

theorem holo_dimension_code209 :
    ((holoCoordinates directData).gram 209).dimension = 9 :=
  holo_dimension_of_queries directData 209 3 9
    holo_representative_code209 holo_gram_dimension003

theorem holo_shape_code209 :
    directData.holoMaps[209]!.representative < 5 ∧
      directData.holoMaps[209]!.signs.size = directData.holoMaps[209]!.pairNumbers.size ∧
      directData.holoMaps[209]!.pairNumbers.size =
        ((holoCoordinates directData).gram 209).dimension := by
  apply holo_shape_of_queries directData 209 3 9
    holo_representative_code209 (by decide)
  · rw [holo_signs_code209]
    decide
  · rw [holo_numbers_code209]
    decide
  · exact holo_gram_dimension003

def mixedNumbers209 : Array Nat := #[254, 854, 1052, 986, 920, 788, 521, 3164, 3362, 3296, 3230, 3554, 3491, 3428, 2743, 2941, 4063, 4261]
def mixedSigns209 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code209 :
    (directData.mixedMaps[209]!.representative,
      directData.mixedMaps[209]!.pairNumbers,
      directData.mixedMaps[209]!.signs) =
        (3,mixedNumbers209,mixedSigns209) := by
  exact projection_of_list_query directData.mixedMaps 209
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers209,mixedSigns209) (by decide +kernel)

theorem mixed_representative_code209 : directData.mixedMaps[209]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers209 mixedSigns209 mixed_map_data_code209

theorem mixed_numbers_code209 : directData.mixedMaps[209]!.pairNumbers = mixedNumbers209 :=
  map_numbers_of_tuple _ 3 mixedNumbers209 mixedSigns209 mixed_map_data_code209

theorem mixed_signs_code209 : directData.mixedMaps[209]!.signs = mixedSigns209 :=
  map_signs_of_tuple _ 3 mixedNumbers209 mixedSigns209 mixed_map_data_code209

theorem mixed_dimension_code209 :
    ((mixedCoordinates directData).gram 209).dimension = 18 :=
  mixed_dimension_of_queries directData 209 3 18
    mixed_representative_code209 mixed_gram_dimension003

theorem mixed_shape_code209 :
    directData.mixedMaps[209]!.representative < 5 ∧
      directData.mixedMaps[209]!.signs.size = directData.mixedMaps[209]!.pairNumbers.size ∧
      directData.mixedMaps[209]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 209).dimension := by
  apply mixed_shape_of_queries directData 209 3 18
    mixed_representative_code209 (by decide)
  · rw [mixed_signs_code209]
    decide
  · rw [mixed_numbers_code209]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers210 : Array Nat := #[949, 1146, 1281]
def holoSigns210 : Array Int := #[1, 1, 1]

theorem holo_map_data_code210 :
    (directData.holoMaps[210]!.representative,
      directData.holoMaps[210]!.pairNumbers,
      directData.holoMaps[210]!.signs) =
        (4,holoNumbers210,holoSigns210) := by
  exact projection_of_list_query directData.holoMaps 210
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers210,holoSigns210) (by decide +kernel)

theorem holo_representative_code210 : directData.holoMaps[210]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers210 holoSigns210 holo_map_data_code210

theorem holo_numbers_code210 : directData.holoMaps[210]!.pairNumbers = holoNumbers210 :=
  map_numbers_of_tuple _ 4 holoNumbers210 holoSigns210 holo_map_data_code210

theorem holo_signs_code210 : directData.holoMaps[210]!.signs = holoSigns210 :=
  map_signs_of_tuple _ 4 holoNumbers210 holoSigns210 holo_map_data_code210

theorem holo_dimension_code210 :
    ((holoCoordinates directData).gram 210).dimension = 3 :=
  holo_dimension_of_queries directData 210 4 3
    holo_representative_code210 holo_gram_dimension004

theorem holo_shape_code210 :
    directData.holoMaps[210]!.representative < 5 ∧
      directData.holoMaps[210]!.signs.size = directData.holoMaps[210]!.pairNumbers.size ∧
      directData.holoMaps[210]!.pairNumbers.size =
        ((holoCoordinates directData).gram 210).dimension := by
  apply holo_shape_of_queries directData 210 4 3
    holo_representative_code210 (by decide)
  · rw [holo_signs_code210]
    decide
  · rw [holo_numbers_code210]
    decide
  · exact holo_gram_dimension004

def mixedNumbers210 : Array Nat := #[1069, 1336, 1534, 4042, 4240, 4303]
def mixedSigns210 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code210 :
    (directData.mixedMaps[210]!.representative,
      directData.mixedMaps[210]!.pairNumbers,
      directData.mixedMaps[210]!.signs) =
        (4,mixedNumbers210,mixedSigns210) := by
  exact projection_of_list_query directData.mixedMaps 210
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers210,mixedSigns210) (by decide +kernel)

theorem mixed_representative_code210 : directData.mixedMaps[210]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers210 mixedSigns210 mixed_map_data_code210

theorem mixed_numbers_code210 : directData.mixedMaps[210]!.pairNumbers = mixedNumbers210 :=
  map_numbers_of_tuple _ 4 mixedNumbers210 mixedSigns210 mixed_map_data_code210

theorem mixed_signs_code210 : directData.mixedMaps[210]!.signs = mixedSigns210 :=
  map_signs_of_tuple _ 4 mixedNumbers210 mixedSigns210 mixed_map_data_code210

theorem mixed_dimension_code210 :
    ((mixedCoordinates directData).gram 210).dimension = 6 :=
  mixed_dimension_of_queries directData 210 4 6
    mixed_representative_code210 mixed_gram_dimension004

theorem mixed_shape_code210 :
    directData.mixedMaps[210]!.representative < 5 ∧
      directData.mixedMaps[210]!.signs.size = directData.mixedMaps[210]!.pairNumbers.size ∧
      directData.mixedMaps[210]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 210).dimension := by
  apply mixed_shape_of_queries directData 210 4 6
    mixed_representative_code210 (by decide)
  · rw [mixed_signs_code210]
    decide
  · rw [mixed_numbers_code210]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers211 : Array Nat := #[939, 1136, 1271]
def holoSigns211 : Array Int := #[1, 1, 1]

theorem holo_map_data_code211 :
    (directData.holoMaps[211]!.representative,
      directData.holoMaps[211]!.pairNumbers,
      directData.holoMaps[211]!.signs) =
        (4,holoNumbers211,holoSigns211) := by
  exact projection_of_list_query directData.holoMaps 211
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers211,holoSigns211) (by decide +kernel)

theorem holo_representative_code211 : directData.holoMaps[211]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers211 holoSigns211 holo_map_data_code211

theorem holo_numbers_code211 : directData.holoMaps[211]!.pairNumbers = holoNumbers211 :=
  map_numbers_of_tuple _ 4 holoNumbers211 holoSigns211 holo_map_data_code211

theorem holo_signs_code211 : directData.holoMaps[211]!.signs = holoSigns211 :=
  map_signs_of_tuple _ 4 holoNumbers211 holoSigns211 holo_map_data_code211

theorem holo_dimension_code211 :
    ((holoCoordinates directData).gram 211).dimension = 3 :=
  holo_dimension_of_queries directData 211 4 3
    holo_representative_code211 holo_gram_dimension004

theorem holo_shape_code211 :
    directData.holoMaps[211]!.representative < 5 ∧
      directData.holoMaps[211]!.signs.size = directData.holoMaps[211]!.pairNumbers.size ∧
      directData.holoMaps[211]!.pairNumbers.size =
        ((holoCoordinates directData).gram 211).dimension := by
  apply holo_shape_of_queries directData 211 4 3
    holo_representative_code211 (by decide)
  · rw [holo_signs_code211]
    decide
  · rw [holo_numbers_code211]
    decide
  · exact holo_gram_dimension004

def mixedNumbers211 : Array Nat := #[1059, 1326, 1524, 3372, 3570, 3633]
def mixedSigns211 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code211 :
    (directData.mixedMaps[211]!.representative,
      directData.mixedMaps[211]!.pairNumbers,
      directData.mixedMaps[211]!.signs) =
        (4,mixedNumbers211,mixedSigns211) := by
  exact projection_of_list_query directData.mixedMaps 211
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers211,mixedSigns211) (by decide +kernel)

theorem mixed_representative_code211 : directData.mixedMaps[211]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers211 mixedSigns211 mixed_map_data_code211

theorem mixed_numbers_code211 : directData.mixedMaps[211]!.pairNumbers = mixedNumbers211 :=
  map_numbers_of_tuple _ 4 mixedNumbers211 mixedSigns211 mixed_map_data_code211

theorem mixed_signs_code211 : directData.mixedMaps[211]!.signs = mixedSigns211 :=
  map_signs_of_tuple _ 4 mixedNumbers211 mixedSigns211 mixed_map_data_code211

theorem mixed_dimension_code211 :
    ((mixedCoordinates directData).gram 211).dimension = 6 :=
  mixed_dimension_of_queries directData 211 4 6
    mixed_representative_code211 mixed_gram_dimension004

theorem mixed_shape_code211 :
    directData.mixedMaps[211]!.representative < 5 ∧
      directData.mixedMaps[211]!.signs.size = directData.mixedMaps[211]!.pairNumbers.size ∧
      directData.mixedMaps[211]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 211).dimension := by
  apply mixed_shape_of_queries directData 211 4 6
    mixed_representative_code211 (by decide)
  · rw [mixed_signs_code211]
    decide
  · rw [mixed_numbers_code211]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers212 : Array Nat := #[257, 560, 728, 673, 617, 504, 946, 1961, 1912]
def holoSigns212 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code212 :
    (directData.holoMaps[212]!.representative,
      directData.holoMaps[212]!.pairNumbers,
      directData.holoMaps[212]!.signs) =
        (3,holoNumbers212,holoSigns212) := by
  exact projection_of_list_query directData.holoMaps 212
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers212,holoSigns212) (by decide +kernel)

theorem holo_representative_code212 : directData.holoMaps[212]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers212 holoSigns212 holo_map_data_code212

theorem holo_numbers_code212 : directData.holoMaps[212]!.pairNumbers = holoNumbers212 :=
  map_numbers_of_tuple _ 3 holoNumbers212 holoSigns212 holo_map_data_code212

theorem holo_signs_code212 : directData.holoMaps[212]!.signs = holoSigns212 :=
  map_signs_of_tuple _ 3 holoNumbers212 holoSigns212 holo_map_data_code212

theorem holo_dimension_code212 :
    ((holoCoordinates directData).gram 212).dimension = 9 :=
  holo_dimension_of_queries directData 212 3 9
    holo_representative_code212 holo_gram_dimension003

theorem holo_shape_code212 :
    directData.holoMaps[212]!.representative < 5 ∧
      directData.holoMaps[212]!.signs.size = directData.holoMaps[212]!.pairNumbers.size ∧
      directData.holoMaps[212]!.pairNumbers.size =
        ((holoCoordinates directData).gram 212).dimension := by
  apply holo_shape_of_queries directData 212 3 9
    holo_representative_code212 (by decide)
  · rw [holo_signs_code212]
    decide
  · rw [holo_numbers_code212]
    decide
  · exact holo_gram_dimension003

def mixedNumbers212 : Array Nat := #[263, 596, 794, 728, 662, 532, 1066, 3830, 4028, 3962, 3896, 4157, 4102, 4228, 3392, 3524, 2732, 2864]
def mixedSigns212 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code212 :
    (directData.mixedMaps[212]!.representative,
      directData.mixedMaps[212]!.pairNumbers,
      directData.mixedMaps[212]!.signs) =
        (3,mixedNumbers212,mixedSigns212) := by
  exact projection_of_list_query directData.mixedMaps 212
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers212,mixedSigns212) (by decide +kernel)

theorem mixed_representative_code212 : directData.mixedMaps[212]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers212 mixedSigns212 mixed_map_data_code212

theorem mixed_numbers_code212 : directData.mixedMaps[212]!.pairNumbers = mixedNumbers212 :=
  map_numbers_of_tuple _ 3 mixedNumbers212 mixedSigns212 mixed_map_data_code212

theorem mixed_signs_code212 : directData.mixedMaps[212]!.signs = mixedSigns212 :=
  map_signs_of_tuple _ 3 mixedNumbers212 mixedSigns212 mixed_map_data_code212

theorem mixed_dimension_code212 :
    ((mixedCoordinates directData).gram 212).dimension = 18 :=
  mixed_dimension_of_queries directData 212 3 18
    mixed_representative_code212 mixed_gram_dimension003

theorem mixed_shape_code212 :
    directData.mixedMaps[212]!.representative < 5 ∧
      directData.mixedMaps[212]!.signs.size = directData.mixedMaps[212]!.pairNumbers.size ∧
      directData.mixedMaps[212]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 212).dimension := by
  apply mixed_shape_of_queries directData 212 3 18
    mixed_representative_code212 (by decide)
  · rw [mixed_signs_code212]
    decide
  · rw [mixed_numbers_code212]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers213 : Array Nat := #[247, 550, 718, 663, 607, 494, 936, 1922, 1971]
def holoSigns213 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code213 :
    (directData.holoMaps[213]!.representative,
      directData.holoMaps[213]!.pairNumbers,
      directData.holoMaps[213]!.signs) =
        (3,holoNumbers213,holoSigns213) := by
  exact projection_of_list_query directData.holoMaps 213
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers213,holoSigns213) (by decide +kernel)

theorem holo_representative_code213 : directData.holoMaps[213]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers213 holoSigns213 holo_map_data_code213

theorem holo_numbers_code213 : directData.holoMaps[213]!.pairNumbers = holoNumbers213 :=
  map_numbers_of_tuple _ 3 holoNumbers213 holoSigns213 holo_map_data_code213

theorem holo_signs_code213 : directData.holoMaps[213]!.signs = holoSigns213 :=
  map_signs_of_tuple _ 3 holoNumbers213 holoSigns213 holo_map_data_code213

theorem holo_dimension_code213 :
    ((holoCoordinates directData).gram 213).dimension = 9 :=
  holo_dimension_of_queries directData 213 3 9
    holo_representative_code213 holo_gram_dimension003

theorem holo_shape_code213 :
    directData.holoMaps[213]!.representative < 5 ∧
      directData.holoMaps[213]!.signs.size = directData.holoMaps[213]!.pairNumbers.size ∧
      directData.holoMaps[213]!.pairNumbers.size =
        ((holoCoordinates directData).gram 213).dimension := by
  apply holo_shape_of_queries directData 213 3 9
    holo_representative_code213 (by decide)
  · rw [holo_signs_code213]
    decide
  · rw [holo_numbers_code213]
    decide
  · exact holo_gram_dimension003

def mixedNumbers213 : Array Nat := #[253, 586, 784, 718, 652, 522, 1056, 3160, 3358, 3292, 3226, 3487, 3432, 3558, 2742, 2874, 4062, 4194]
def mixedSigns213 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code213 :
    (directData.mixedMaps[213]!.representative,
      directData.mixedMaps[213]!.pairNumbers,
      directData.mixedMaps[213]!.signs) =
        (3,mixedNumbers213,mixedSigns213) := by
  exact projection_of_list_query directData.mixedMaps 213
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers213,mixedSigns213) (by decide +kernel)

theorem mixed_representative_code213 : directData.mixedMaps[213]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers213 mixedSigns213 mixed_map_data_code213

theorem mixed_numbers_code213 : directData.mixedMaps[213]!.pairNumbers = mixedNumbers213 :=
  map_numbers_of_tuple _ 3 mixedNumbers213 mixedSigns213 mixed_map_data_code213

theorem mixed_signs_code213 : directData.mixedMaps[213]!.signs = mixedSigns213 :=
  map_signs_of_tuple _ 3 mixedNumbers213 mixedSigns213 mixed_map_data_code213

theorem mixed_dimension_code213 :
    ((mixedCoordinates directData).gram 213).dimension = 18 :=
  mixed_dimension_of_queries directData 213 3 18
    mixed_representative_code213 mixed_gram_dimension003

theorem mixed_shape_code213 :
    directData.mixedMaps[213]!.representative < 5 ∧
      directData.mixedMaps[213]!.signs.size = directData.mixedMaps[213]!.pairNumbers.size ∧
      directData.mixedMaps[213]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 213).dimension := by
  apply mixed_shape_of_queries directData 213 3 18
    mixed_representative_code213 (by decide)
  · rw [mixed_signs_code213]
    decide
  · rw [mixed_numbers_code213]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers214 : Array Nat := #[735, 1145, 1236]
def holoSigns214 : Array Int := #[1, 1, 1]

theorem holo_map_data_code214 :
    (directData.holoMaps[214]!.representative,
      directData.holoMaps[214]!.pairNumbers,
      directData.holoMaps[214]!.signs) =
        (4,holoNumbers214,holoSigns214) := by
  exact projection_of_list_query directData.holoMaps 214
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers214,holoSigns214) (by decide +kernel)

theorem holo_representative_code214 : directData.holoMaps[214]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers214 holoSigns214 holo_map_data_code214

theorem holo_numbers_code214 : directData.holoMaps[214]!.pairNumbers = holoNumbers214 :=
  map_numbers_of_tuple _ 4 holoNumbers214 holoSigns214 holo_map_data_code214

theorem holo_signs_code214 : directData.holoMaps[214]!.signs = holoSigns214 :=
  map_signs_of_tuple _ 4 holoNumbers214 holoSigns214 holo_map_data_code214

theorem holo_dimension_code214 :
    ((holoCoordinates directData).gram 214).dimension = 3 :=
  holo_dimension_of_queries directData 214 4 3
    holo_representative_code214 holo_gram_dimension004

theorem holo_shape_code214 :
    directData.holoMaps[214]!.representative < 5 ∧
      directData.holoMaps[214]!.signs.size = directData.holoMaps[214]!.pairNumbers.size ∧
      directData.holoMaps[214]!.pairNumbers.size =
        ((holoCoordinates directData).gram 214).dimension := by
  apply holo_shape_of_queries directData 214 4 3
    holo_representative_code214 (by decide)
  · rw [holo_signs_code214]
    decide
  · rw [holo_numbers_code214]
    decide
  · exact holo_gram_dimension004

def mixedNumbers214 : Array Nat := #[801, 1335, 1467, 4041, 4173, 4299]
def mixedSigns214 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code214 :
    (directData.mixedMaps[214]!.representative,
      directData.mixedMaps[214]!.pairNumbers,
      directData.mixedMaps[214]!.signs) =
        (4,mixedNumbers214,mixedSigns214) := by
  exact projection_of_list_query directData.mixedMaps 214
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers214,mixedSigns214) (by decide +kernel)

theorem mixed_representative_code214 : directData.mixedMaps[214]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers214 mixedSigns214 mixed_map_data_code214

theorem mixed_numbers_code214 : directData.mixedMaps[214]!.pairNumbers = mixedNumbers214 :=
  map_numbers_of_tuple _ 4 mixedNumbers214 mixedSigns214 mixed_map_data_code214

theorem mixed_signs_code214 : directData.mixedMaps[214]!.signs = mixedSigns214 :=
  map_signs_of_tuple _ 4 mixedNumbers214 mixedSigns214 mixed_map_data_code214

theorem mixed_dimension_code214 :
    ((mixedCoordinates directData).gram 214).dimension = 6 :=
  mixed_dimension_of_queries directData 214 4 6
    mixed_representative_code214 mixed_gram_dimension004

theorem mixed_shape_code214 :
    directData.mixedMaps[214]!.representative < 5 ∧
      directData.mixedMaps[214]!.signs.size = directData.mixedMaps[214]!.pairNumbers.size ∧
      directData.mixedMaps[214]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 214).dimension := by
  apply mixed_shape_of_queries directData 214 4 6
    mixed_representative_code214 (by decide)
  · rw [mixed_signs_code214]
    decide
  · rw [mixed_numbers_code214]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers215 : Array Nat := #[725, 1135, 1226]
def holoSigns215 : Array Int := #[1, 1, 1]

theorem holo_map_data_code215 :
    (directData.holoMaps[215]!.representative,
      directData.holoMaps[215]!.pairNumbers,
      directData.holoMaps[215]!.signs) =
        (4,holoNumbers215,holoSigns215) := by
  exact projection_of_list_query directData.holoMaps 215
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers215,holoSigns215) (by decide +kernel)

theorem holo_representative_code215 : directData.holoMaps[215]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers215 holoSigns215 holo_map_data_code215

theorem holo_numbers_code215 : directData.holoMaps[215]!.pairNumbers = holoNumbers215 :=
  map_numbers_of_tuple _ 4 holoNumbers215 holoSigns215 holo_map_data_code215

theorem holo_signs_code215 : directData.holoMaps[215]!.signs = holoSigns215 :=
  map_signs_of_tuple _ 4 holoNumbers215 holoSigns215 holo_map_data_code215

theorem holo_dimension_code215 :
    ((holoCoordinates directData).gram 215).dimension = 3 :=
  holo_dimension_of_queries directData 215 4 3
    holo_representative_code215 holo_gram_dimension004

theorem holo_shape_code215 :
    directData.holoMaps[215]!.representative < 5 ∧
      directData.holoMaps[215]!.signs.size = directData.holoMaps[215]!.pairNumbers.size ∧
      directData.holoMaps[215]!.pairNumbers.size =
        ((holoCoordinates directData).gram 215).dimension := by
  apply holo_shape_of_queries directData 215 4 3
    holo_representative_code215 (by decide)
  · rw [holo_signs_code215]
    decide
  · rw [holo_numbers_code215]
    decide
  · exact holo_gram_dimension004

def mixedNumbers215 : Array Nat := #[791, 1325, 1457, 3371, 3503, 3629]
def mixedSigns215 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code215 :
    (directData.mixedMaps[215]!.representative,
      directData.mixedMaps[215]!.pairNumbers,
      directData.mixedMaps[215]!.signs) =
        (4,mixedNumbers215,mixedSigns215) := by
  exact projection_of_list_query directData.mixedMaps 215
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers215,mixedSigns215) (by decide +kernel)

theorem mixed_representative_code215 : directData.mixedMaps[215]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers215 mixedSigns215 mixed_map_data_code215

theorem mixed_numbers_code215 : directData.mixedMaps[215]!.pairNumbers = mixedNumbers215 :=
  map_numbers_of_tuple _ 4 mixedNumbers215 mixedSigns215 mixed_map_data_code215

theorem mixed_signs_code215 : directData.mixedMaps[215]!.signs = mixedSigns215 :=
  map_signs_of_tuple _ 4 mixedNumbers215 mixedSigns215 mixed_map_data_code215

theorem mixed_dimension_code215 :
    ((mixedCoordinates directData).gram 215).dimension = 6 :=
  mixed_dimension_of_queries directData 215 4 6
    mixed_representative_code215 mixed_gram_dimension004

theorem mixed_shape_code215 :
    directData.mixedMaps[215]!.representative < 5 ∧
      directData.mixedMaps[215]!.signs.size = directData.mixedMaps[215]!.pairNumbers.size ∧
      directData.mixedMaps[215]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 215).dimension := by
  apply mixed_shape_of_queries directData 215 4 6
    mixed_representative_code215 (by decide)
  · rw [mixed_signs_code215]
    decide
  · rw [mixed_numbers_code215]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers216 : Array Nat := #[194, 785, 890, 840, 943, 676, 443, 1984, 1886]
def holoSigns216 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code216 :
    (directData.holoMaps[216]!.representative,
      directData.holoMaps[216]!.pairNumbers,
      directData.holoMaps[216]!.signs) =
        (3,holoNumbers216,holoSigns216) := by
  exact projection_of_list_query directData.holoMaps 216
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers216,holoSigns216) (by decide +kernel)

theorem holo_representative_code216 : directData.holoMaps[216]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers216 holoSigns216 holo_map_data_code216

theorem holo_numbers_code216 : directData.holoMaps[216]!.pairNumbers = holoNumbers216 :=
  map_numbers_of_tuple _ 3 holoNumbers216 holoSigns216 holo_map_data_code216

theorem holo_signs_code216 : directData.holoMaps[216]!.signs = holoSigns216 :=
  map_signs_of_tuple _ 3 holoNumbers216 holoSigns216 holo_map_data_code216

theorem holo_dimension_code216 :
    ((holoCoordinates directData).gram 216).dimension = 9 :=
  holo_dimension_of_queries directData 216 3 9
    holo_representative_code216 holo_gram_dimension003

theorem holo_shape_code216 :
    directData.holoMaps[216]!.representative < 5 ∧
      directData.holoMaps[216]!.signs.size = directData.holoMaps[216]!.pairNumbers.size ∧
      directData.holoMaps[216]!.pairNumbers.size =
        ((holoCoordinates directData).gram 216).dimension := by
  apply holo_shape_of_queries directData 216 3 9
    holo_representative_code216 (by decide)
  · rw [holo_signs_code216]
    decide
  · rw [holo_numbers_code216]
    decide
  · exact holo_gram_dimension003

def mixedNumbers216 : Array Nat := #[197, 863, 995, 931, 1063, 731, 464, 3833, 3965, 3901, 4033, 4223, 4160, 4097, 3326, 3590, 2666, 2930]
def mixedSigns216 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code216 :
    (directData.mixedMaps[216]!.representative,
      directData.mixedMaps[216]!.pairNumbers,
      directData.mixedMaps[216]!.signs) =
        (3,mixedNumbers216,mixedSigns216) := by
  exact projection_of_list_query directData.mixedMaps 216
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers216,mixedSigns216) (by decide +kernel)

theorem mixed_representative_code216 : directData.mixedMaps[216]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers216 mixedSigns216 mixed_map_data_code216

theorem mixed_numbers_code216 : directData.mixedMaps[216]!.pairNumbers = mixedNumbers216 :=
  map_numbers_of_tuple _ 3 mixedNumbers216 mixedSigns216 mixed_map_data_code216

theorem mixed_signs_code216 : directData.mixedMaps[216]!.signs = mixedSigns216 :=
  map_signs_of_tuple _ 3 mixedNumbers216 mixedSigns216 mixed_map_data_code216

theorem mixed_dimension_code216 :
    ((mixedCoordinates directData).gram 216).dimension = 18 :=
  mixed_dimension_of_queries directData 216 3 18
    mixed_representative_code216 mixed_gram_dimension003

theorem mixed_shape_code216 :
    directData.mixedMaps[216]!.representative < 5 ∧
      directData.mixedMaps[216]!.signs.size = directData.mixedMaps[216]!.pairNumbers.size ∧
      directData.mixedMaps[216]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 216).dimension := by
  apply mixed_shape_of_queries directData 216 3 18
    mixed_representative_code216 (by decide)
  · rw [mixed_signs_code216]
    decide
  · rw [mixed_numbers_code216]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers217 : Array Nat := #[184, 775, 880, 830, 933, 666, 433, 1896, 1994]
def holoSigns217 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem holo_map_data_code217 :
    (directData.holoMaps[217]!.representative,
      directData.holoMaps[217]!.pairNumbers,
      directData.holoMaps[217]!.signs) =
        (3,holoNumbers217,holoSigns217) := by
  exact projection_of_list_query directData.holoMaps 217
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,holoNumbers217,holoSigns217) (by decide +kernel)

theorem holo_representative_code217 : directData.holoMaps[217]!.representative = 3 :=
  map_representative_of_tuple _ 3 holoNumbers217 holoSigns217 holo_map_data_code217

theorem holo_numbers_code217 : directData.holoMaps[217]!.pairNumbers = holoNumbers217 :=
  map_numbers_of_tuple _ 3 holoNumbers217 holoSigns217 holo_map_data_code217

theorem holo_signs_code217 : directData.holoMaps[217]!.signs = holoSigns217 :=
  map_signs_of_tuple _ 3 holoNumbers217 holoSigns217 holo_map_data_code217

theorem holo_dimension_code217 :
    ((holoCoordinates directData).gram 217).dimension = 9 :=
  holo_dimension_of_queries directData 217 3 9
    holo_representative_code217 holo_gram_dimension003

theorem holo_shape_code217 :
    directData.holoMaps[217]!.representative < 5 ∧
      directData.holoMaps[217]!.signs.size = directData.holoMaps[217]!.pairNumbers.size ∧
      directData.holoMaps[217]!.pairNumbers.size =
        ((holoCoordinates directData).gram 217).dimension := by
  apply holo_shape_of_queries directData 217 3 9
    holo_representative_code217 (by decide)
  · rw [holo_signs_code217]
    decide
  · rw [holo_numbers_code217]
    decide
  · exact holo_gram_dimension003

def mixedNumbers217 : Array Nat := #[187, 853, 985, 921, 1053, 721, 454, 3163, 3295, 3231, 3363, 3553, 3490, 3427, 2676, 2940, 3996, 4260]
def mixedSigns217 : Array Int := #[1, 1, 1, (-1), (-1), (-1), (-1), 1, 1, (-1), (-1), 1, (-1), (-1), (-1), (-1), (-1), (-1)]

theorem mixed_map_data_code217 :
    (directData.mixedMaps[217]!.representative,
      directData.mixedMaps[217]!.pairNumbers,
      directData.mixedMaps[217]!.signs) =
        (3,mixedNumbers217,mixedSigns217) := by
  exact projection_of_list_query directData.mixedMaps 217
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (3,mixedNumbers217,mixedSigns217) (by decide +kernel)

theorem mixed_representative_code217 : directData.mixedMaps[217]!.representative = 3 :=
  map_representative_of_tuple _ 3 mixedNumbers217 mixedSigns217 mixed_map_data_code217

theorem mixed_numbers_code217 : directData.mixedMaps[217]!.pairNumbers = mixedNumbers217 :=
  map_numbers_of_tuple _ 3 mixedNumbers217 mixedSigns217 mixed_map_data_code217

theorem mixed_signs_code217 : directData.mixedMaps[217]!.signs = mixedSigns217 :=
  map_signs_of_tuple _ 3 mixedNumbers217 mixedSigns217 mixed_map_data_code217

theorem mixed_dimension_code217 :
    ((mixedCoordinates directData).gram 217).dimension = 18 :=
  mixed_dimension_of_queries directData 217 3 18
    mixed_representative_code217 mixed_gram_dimension003

theorem mixed_shape_code217 :
    directData.mixedMaps[217]!.representative < 5 ∧
      directData.mixedMaps[217]!.signs.size = directData.mixedMaps[217]!.pairNumbers.size ∧
      directData.mixedMaps[217]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 217).dimension := by
  apply mixed_shape_of_queries directData 217 3 18
    mixed_representative_code217 (by decide)
  · rw [mixed_signs_code217]
    decide
  · rw [mixed_numbers_code217]
    decide
  · exact mixed_gram_dimension003

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates
open Codes000Data CachedCodeQueries

def holoNumbers218 : Array Nat := #[897, 1098, 1280]
def holoSigns218 : Array Int := #[1, 1, 1]

theorem holo_map_data_code218 :
    (directData.holoMaps[218]!.representative,
      directData.holoMaps[218]!.pairNumbers,
      directData.holoMaps[218]!.signs) =
        (4,holoNumbers218,holoSigns218) := by
  exact projection_of_list_query directData.holoMaps 218
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,holoNumbers218,holoSigns218) (by decide +kernel)

theorem holo_representative_code218 : directData.holoMaps[218]!.representative = 4 :=
  map_representative_of_tuple _ 4 holoNumbers218 holoSigns218 holo_map_data_code218

theorem holo_numbers_code218 : directData.holoMaps[218]!.pairNumbers = holoNumbers218 :=
  map_numbers_of_tuple _ 4 holoNumbers218 holoSigns218 holo_map_data_code218

theorem holo_signs_code218 : directData.holoMaps[218]!.signs = holoSigns218 :=
  map_signs_of_tuple _ 4 holoNumbers218 holoSigns218 holo_map_data_code218

theorem holo_dimension_code218 :
    ((holoCoordinates directData).gram 218).dimension = 3 :=
  holo_dimension_of_queries directData 218 4 3
    holo_representative_code218 holo_gram_dimension004

theorem holo_shape_code218 :
    directData.holoMaps[218]!.representative < 5 ∧
      directData.holoMaps[218]!.signs.size = directData.holoMaps[218]!.pairNumbers.size ∧
      directData.holoMaps[218]!.pairNumbers.size =
        ((holoCoordinates directData).gram 218).dimension := by
  apply holo_shape_of_queries directData 218 4 3
    holo_representative_code218 (by decide)
  · rw [holo_signs_code218]
    decide
  · rw [holo_numbers_code218]
    decide
  · exact holo_gram_dimension004

def mixedNumbers218 : Array Nat := #[1002, 1269, 1533, 3975, 4239, 4302]
def mixedSigns218 : Array Int := #[1, 1, 1, 1, 1, 1]

theorem mixed_map_data_code218 :
    (directData.mixedMaps[218]!.representative,
      directData.mixedMaps[218]!.pairNumbers,
      directData.mixedMaps[218]!.signs) =
        (4,mixedNumbers218,mixedSigns218) := by
  exact projection_of_list_query directData.mixedMaps 218
    (fun m : BlockMap => (m.representative,m.pairNumbers,m.signs))
    (4,mixedNumbers218,mixedSigns218) (by decide +kernel)

theorem mixed_representative_code218 : directData.mixedMaps[218]!.representative = 4 :=
  map_representative_of_tuple _ 4 mixedNumbers218 mixedSigns218 mixed_map_data_code218

theorem mixed_numbers_code218 : directData.mixedMaps[218]!.pairNumbers = mixedNumbers218 :=
  map_numbers_of_tuple _ 4 mixedNumbers218 mixedSigns218 mixed_map_data_code218

theorem mixed_signs_code218 : directData.mixedMaps[218]!.signs = mixedSigns218 :=
  map_signs_of_tuple _ 4 mixedNumbers218 mixedSigns218 mixed_map_data_code218

theorem mixed_dimension_code218 :
    ((mixedCoordinates directData).gram 218).dimension = 6 :=
  mixed_dimension_of_queries directData 218 4 6
    mixed_representative_code218 mixed_gram_dimension004

theorem mixed_shape_code218 :
    directData.mixedMaps[218]!.representative < 5 ∧
      directData.mixedMaps[218]!.signs.size = directData.mixedMaps[218]!.pairNumbers.size ∧
      directData.mixedMaps[218]!.pairNumbers.size =
        ((mixedCoordinates directData).gram 218).dimension := by
  apply mixed_shape_of_queries directData 218 4 6
    mixed_representative_code218 (by decide)
  · rw [mixed_signs_code218]
    decide
  · rw [mixed_numbers_code218]
    decide
  · exact mixed_gram_dimension004

end PauliDirectGramDraft.FiniteBlockCertificates.Codes208Data
