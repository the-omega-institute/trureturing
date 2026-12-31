/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code208 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes208.holo_rows_code208
   digest: Exact holo_rows_code208 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode208.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode208.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode209.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode209.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode210.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode210.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode211.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode211.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode212.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode212.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode213.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode213.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode214.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode214.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode215.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode215.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode216.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode216.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode217.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode217.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode218.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode218.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode219.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode219.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode220.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode220.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode221.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode221.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode222.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode222.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.HoloCode223.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes208Data.MixedCode223.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code208 :
    directData.holoMaps[208]!.representative < 5 ∧
    directData.holoMaps[208]!.signs.size =
      directData.holoMaps[208]!.pairNumbers.size ∧
    directData.holoMaps[208]!.pairNumbers.size =
      ((holoCoordinates directData).gram 208).dimension := by
  exact Codes208Data.holo_shape_code208

theorem holo_rows_code208 :
    ∀ i : Fin ((holoCoordinates directData).gram 208).dimension,
      HoloRowSound directData (208 : Fin 256) i := by
  exact Codes208Data.holo_rows_code208

theorem mixed_map_shape_code208 :
    directData.mixedMaps[208]!.representative < 5 ∧
    directData.mixedMaps[208]!.signs.size =
      directData.mixedMaps[208]!.pairNumbers.size ∧
    directData.mixedMaps[208]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 208).dimension := by
  exact Codes208Data.mixed_shape_code208

theorem mixed_rows_code208 :
    ∀ i : Fin ((mixedCoordinates directData).gram 208).dimension,
      MixedRowSound directData (208 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code208

theorem holo_map_shape_code209 :
    directData.holoMaps[209]!.representative < 5 ∧
    directData.holoMaps[209]!.signs.size =
      directData.holoMaps[209]!.pairNumbers.size ∧
    directData.holoMaps[209]!.pairNumbers.size =
      ((holoCoordinates directData).gram 209).dimension := by
  exact Codes208Data.holo_shape_code209

theorem holo_rows_code209 :
    ∀ i : Fin ((holoCoordinates directData).gram 209).dimension,
      HoloRowSound directData (209 : Fin 256) i := by
  exact Codes208Data.holo_rows_code209

theorem mixed_map_shape_code209 :
    directData.mixedMaps[209]!.representative < 5 ∧
    directData.mixedMaps[209]!.signs.size =
      directData.mixedMaps[209]!.pairNumbers.size ∧
    directData.mixedMaps[209]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 209).dimension := by
  exact Codes208Data.mixed_shape_code209

theorem mixed_rows_code209 :
    ∀ i : Fin ((mixedCoordinates directData).gram 209).dimension,
      MixedRowSound directData (209 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code209

theorem holo_map_shape_code210 :
    directData.holoMaps[210]!.representative < 5 ∧
    directData.holoMaps[210]!.signs.size =
      directData.holoMaps[210]!.pairNumbers.size ∧
    directData.holoMaps[210]!.pairNumbers.size =
      ((holoCoordinates directData).gram 210).dimension := by
  exact Codes208Data.holo_shape_code210

theorem holo_rows_code210 :
    ∀ i : Fin ((holoCoordinates directData).gram 210).dimension,
      HoloRowSound directData (210 : Fin 256) i := by
  exact Codes208Data.holo_rows_code210

theorem mixed_map_shape_code210 :
    directData.mixedMaps[210]!.representative < 5 ∧
    directData.mixedMaps[210]!.signs.size =
      directData.mixedMaps[210]!.pairNumbers.size ∧
    directData.mixedMaps[210]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 210).dimension := by
  exact Codes208Data.mixed_shape_code210

theorem mixed_rows_code210 :
    ∀ i : Fin ((mixedCoordinates directData).gram 210).dimension,
      MixedRowSound directData (210 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code210

theorem holo_map_shape_code211 :
    directData.holoMaps[211]!.representative < 5 ∧
    directData.holoMaps[211]!.signs.size =
      directData.holoMaps[211]!.pairNumbers.size ∧
    directData.holoMaps[211]!.pairNumbers.size =
      ((holoCoordinates directData).gram 211).dimension := by
  exact Codes208Data.holo_shape_code211

theorem holo_rows_code211 :
    ∀ i : Fin ((holoCoordinates directData).gram 211).dimension,
      HoloRowSound directData (211 : Fin 256) i := by
  exact Codes208Data.holo_rows_code211

theorem mixed_map_shape_code211 :
    directData.mixedMaps[211]!.representative < 5 ∧
    directData.mixedMaps[211]!.signs.size =
      directData.mixedMaps[211]!.pairNumbers.size ∧
    directData.mixedMaps[211]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 211).dimension := by
  exact Codes208Data.mixed_shape_code211

theorem mixed_rows_code211 :
    ∀ i : Fin ((mixedCoordinates directData).gram 211).dimension,
      MixedRowSound directData (211 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code211

theorem holo_map_shape_code212 :
    directData.holoMaps[212]!.representative < 5 ∧
    directData.holoMaps[212]!.signs.size =
      directData.holoMaps[212]!.pairNumbers.size ∧
    directData.holoMaps[212]!.pairNumbers.size =
      ((holoCoordinates directData).gram 212).dimension := by
  exact Codes208Data.holo_shape_code212

theorem holo_rows_code212 :
    ∀ i : Fin ((holoCoordinates directData).gram 212).dimension,
      HoloRowSound directData (212 : Fin 256) i := by
  exact Codes208Data.holo_rows_code212

theorem mixed_map_shape_code212 :
    directData.mixedMaps[212]!.representative < 5 ∧
    directData.mixedMaps[212]!.signs.size =
      directData.mixedMaps[212]!.pairNumbers.size ∧
    directData.mixedMaps[212]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 212).dimension := by
  exact Codes208Data.mixed_shape_code212

theorem mixed_rows_code212 :
    ∀ i : Fin ((mixedCoordinates directData).gram 212).dimension,
      MixedRowSound directData (212 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code212

theorem holo_map_shape_code213 :
    directData.holoMaps[213]!.representative < 5 ∧
    directData.holoMaps[213]!.signs.size =
      directData.holoMaps[213]!.pairNumbers.size ∧
    directData.holoMaps[213]!.pairNumbers.size =
      ((holoCoordinates directData).gram 213).dimension := by
  exact Codes208Data.holo_shape_code213

theorem holo_rows_code213 :
    ∀ i : Fin ((holoCoordinates directData).gram 213).dimension,
      HoloRowSound directData (213 : Fin 256) i := by
  exact Codes208Data.holo_rows_code213

theorem mixed_map_shape_code213 :
    directData.mixedMaps[213]!.representative < 5 ∧
    directData.mixedMaps[213]!.signs.size =
      directData.mixedMaps[213]!.pairNumbers.size ∧
    directData.mixedMaps[213]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 213).dimension := by
  exact Codes208Data.mixed_shape_code213

theorem mixed_rows_code213 :
    ∀ i : Fin ((mixedCoordinates directData).gram 213).dimension,
      MixedRowSound directData (213 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code213

theorem holo_map_shape_code214 :
    directData.holoMaps[214]!.representative < 5 ∧
    directData.holoMaps[214]!.signs.size =
      directData.holoMaps[214]!.pairNumbers.size ∧
    directData.holoMaps[214]!.pairNumbers.size =
      ((holoCoordinates directData).gram 214).dimension := by
  exact Codes208Data.holo_shape_code214

theorem holo_rows_code214 :
    ∀ i : Fin ((holoCoordinates directData).gram 214).dimension,
      HoloRowSound directData (214 : Fin 256) i := by
  exact Codes208Data.holo_rows_code214

theorem mixed_map_shape_code214 :
    directData.mixedMaps[214]!.representative < 5 ∧
    directData.mixedMaps[214]!.signs.size =
      directData.mixedMaps[214]!.pairNumbers.size ∧
    directData.mixedMaps[214]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 214).dimension := by
  exact Codes208Data.mixed_shape_code214

theorem mixed_rows_code214 :
    ∀ i : Fin ((mixedCoordinates directData).gram 214).dimension,
      MixedRowSound directData (214 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code214

theorem holo_map_shape_code215 :
    directData.holoMaps[215]!.representative < 5 ∧
    directData.holoMaps[215]!.signs.size =
      directData.holoMaps[215]!.pairNumbers.size ∧
    directData.holoMaps[215]!.pairNumbers.size =
      ((holoCoordinates directData).gram 215).dimension := by
  exact Codes208Data.holo_shape_code215

theorem holo_rows_code215 :
    ∀ i : Fin ((holoCoordinates directData).gram 215).dimension,
      HoloRowSound directData (215 : Fin 256) i := by
  exact Codes208Data.holo_rows_code215

theorem mixed_map_shape_code215 :
    directData.mixedMaps[215]!.representative < 5 ∧
    directData.mixedMaps[215]!.signs.size =
      directData.mixedMaps[215]!.pairNumbers.size ∧
    directData.mixedMaps[215]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 215).dimension := by
  exact Codes208Data.mixed_shape_code215

theorem mixed_rows_code215 :
    ∀ i : Fin ((mixedCoordinates directData).gram 215).dimension,
      MixedRowSound directData (215 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code215

theorem holo_map_shape_code216 :
    directData.holoMaps[216]!.representative < 5 ∧
    directData.holoMaps[216]!.signs.size =
      directData.holoMaps[216]!.pairNumbers.size ∧
    directData.holoMaps[216]!.pairNumbers.size =
      ((holoCoordinates directData).gram 216).dimension := by
  exact Codes208Data.holo_shape_code216

theorem holo_rows_code216 :
    ∀ i : Fin ((holoCoordinates directData).gram 216).dimension,
      HoloRowSound directData (216 : Fin 256) i := by
  exact Codes208Data.holo_rows_code216

theorem mixed_map_shape_code216 :
    directData.mixedMaps[216]!.representative < 5 ∧
    directData.mixedMaps[216]!.signs.size =
      directData.mixedMaps[216]!.pairNumbers.size ∧
    directData.mixedMaps[216]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 216).dimension := by
  exact Codes208Data.mixed_shape_code216

theorem mixed_rows_code216 :
    ∀ i : Fin ((mixedCoordinates directData).gram 216).dimension,
      MixedRowSound directData (216 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code216

theorem holo_map_shape_code217 :
    directData.holoMaps[217]!.representative < 5 ∧
    directData.holoMaps[217]!.signs.size =
      directData.holoMaps[217]!.pairNumbers.size ∧
    directData.holoMaps[217]!.pairNumbers.size =
      ((holoCoordinates directData).gram 217).dimension := by
  exact Codes208Data.holo_shape_code217

theorem holo_rows_code217 :
    ∀ i : Fin ((holoCoordinates directData).gram 217).dimension,
      HoloRowSound directData (217 : Fin 256) i := by
  exact Codes208Data.holo_rows_code217

theorem mixed_map_shape_code217 :
    directData.mixedMaps[217]!.representative < 5 ∧
    directData.mixedMaps[217]!.signs.size =
      directData.mixedMaps[217]!.pairNumbers.size ∧
    directData.mixedMaps[217]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 217).dimension := by
  exact Codes208Data.mixed_shape_code217

theorem mixed_rows_code217 :
    ∀ i : Fin ((mixedCoordinates directData).gram 217).dimension,
      MixedRowSound directData (217 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code217

theorem holo_map_shape_code218 :
    directData.holoMaps[218]!.representative < 5 ∧
    directData.holoMaps[218]!.signs.size =
      directData.holoMaps[218]!.pairNumbers.size ∧
    directData.holoMaps[218]!.pairNumbers.size =
      ((holoCoordinates directData).gram 218).dimension := by
  exact Codes208Data.holo_shape_code218

theorem holo_rows_code218 :
    ∀ i : Fin ((holoCoordinates directData).gram 218).dimension,
      HoloRowSound directData (218 : Fin 256) i := by
  exact Codes208Data.holo_rows_code218

theorem mixed_map_shape_code218 :
    directData.mixedMaps[218]!.representative < 5 ∧
    directData.mixedMaps[218]!.signs.size =
      directData.mixedMaps[218]!.pairNumbers.size ∧
    directData.mixedMaps[218]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 218).dimension := by
  exact Codes208Data.mixed_shape_code218

theorem mixed_rows_code218 :
    ∀ i : Fin ((mixedCoordinates directData).gram 218).dimension,
      MixedRowSound directData (218 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code218

theorem holo_map_shape_code219 :
    directData.holoMaps[219]!.representative < 5 ∧
    directData.holoMaps[219]!.signs.size =
      directData.holoMaps[219]!.pairNumbers.size ∧
    directData.holoMaps[219]!.pairNumbers.size =
      ((holoCoordinates directData).gram 219).dimension := by
  exact Codes208Data.holo_shape_code219

theorem holo_rows_code219 :
    ∀ i : Fin ((holoCoordinates directData).gram 219).dimension,
      HoloRowSound directData (219 : Fin 256) i := by
  exact Codes208Data.holo_rows_code219

theorem mixed_map_shape_code219 :
    directData.mixedMaps[219]!.representative < 5 ∧
    directData.mixedMaps[219]!.signs.size =
      directData.mixedMaps[219]!.pairNumbers.size ∧
    directData.mixedMaps[219]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 219).dimension := by
  exact Codes208Data.mixed_shape_code219

theorem mixed_rows_code219 :
    ∀ i : Fin ((mixedCoordinates directData).gram 219).dimension,
      MixedRowSound directData (219 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code219

theorem holo_map_shape_code220 :
    directData.holoMaps[220]!.representative < 5 ∧
    directData.holoMaps[220]!.signs.size =
      directData.holoMaps[220]!.pairNumbers.size ∧
    directData.holoMaps[220]!.pairNumbers.size =
      ((holoCoordinates directData).gram 220).dimension := by
  exact Codes208Data.holo_shape_code220

theorem holo_rows_code220 :
    ∀ i : Fin ((holoCoordinates directData).gram 220).dimension,
      HoloRowSound directData (220 : Fin 256) i := by
  exact Codes208Data.holo_rows_code220

theorem mixed_map_shape_code220 :
    directData.mixedMaps[220]!.representative < 5 ∧
    directData.mixedMaps[220]!.signs.size =
      directData.mixedMaps[220]!.pairNumbers.size ∧
    directData.mixedMaps[220]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 220).dimension := by
  exact Codes208Data.mixed_shape_code220

theorem mixed_rows_code220 :
    ∀ i : Fin ((mixedCoordinates directData).gram 220).dimension,
      MixedRowSound directData (220 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code220

theorem holo_map_shape_code221 :
    directData.holoMaps[221]!.representative < 5 ∧
    directData.holoMaps[221]!.signs.size =
      directData.holoMaps[221]!.pairNumbers.size ∧
    directData.holoMaps[221]!.pairNumbers.size =
      ((holoCoordinates directData).gram 221).dimension := by
  exact Codes208Data.holo_shape_code221

theorem holo_rows_code221 :
    ∀ i : Fin ((holoCoordinates directData).gram 221).dimension,
      HoloRowSound directData (221 : Fin 256) i := by
  exact Codes208Data.holo_rows_code221

theorem mixed_map_shape_code221 :
    directData.mixedMaps[221]!.representative < 5 ∧
    directData.mixedMaps[221]!.signs.size =
      directData.mixedMaps[221]!.pairNumbers.size ∧
    directData.mixedMaps[221]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 221).dimension := by
  exact Codes208Data.mixed_shape_code221

theorem mixed_rows_code221 :
    ∀ i : Fin ((mixedCoordinates directData).gram 221).dimension,
      MixedRowSound directData (221 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code221

theorem holo_map_shape_code222 :
    directData.holoMaps[222]!.representative < 5 ∧
    directData.holoMaps[222]!.signs.size =
      directData.holoMaps[222]!.pairNumbers.size ∧
    directData.holoMaps[222]!.pairNumbers.size =
      ((holoCoordinates directData).gram 222).dimension := by
  exact Codes208Data.holo_shape_code222

theorem holo_rows_code222 :
    ∀ i : Fin ((holoCoordinates directData).gram 222).dimension,
      HoloRowSound directData (222 : Fin 256) i := by
  exact Codes208Data.holo_rows_code222

theorem mixed_map_shape_code222 :
    directData.mixedMaps[222]!.representative < 5 ∧
    directData.mixedMaps[222]!.signs.size =
      directData.mixedMaps[222]!.pairNumbers.size ∧
    directData.mixedMaps[222]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 222).dimension := by
  exact Codes208Data.mixed_shape_code222

theorem mixed_rows_code222 :
    ∀ i : Fin ((mixedCoordinates directData).gram 222).dimension,
      MixedRowSound directData (222 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code222

theorem holo_map_shape_code223 :
    directData.holoMaps[223]!.representative < 5 ∧
    directData.holoMaps[223]!.signs.size =
      directData.holoMaps[223]!.pairNumbers.size ∧
    directData.holoMaps[223]!.pairNumbers.size =
      ((holoCoordinates directData).gram 223).dimension := by
  exact Codes208Data.holo_shape_code223

theorem holo_rows_code223 :
    ∀ i : Fin ((holoCoordinates directData).gram 223).dimension,
      HoloRowSound directData (223 : Fin 256) i := by
  exact Codes208Data.holo_rows_code223

theorem mixed_map_shape_code223 :
    directData.mixedMaps[223]!.representative < 5 ∧
    directData.mixedMaps[223]!.signs.size =
      directData.mixedMaps[223]!.pairNumbers.size ∧
    directData.mixedMaps[223]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 223).dimension := by
  exact Codes208Data.mixed_shape_code223

theorem mixed_rows_code223 :
    ∀ i : Fin ((mixedCoordinates directData).gram 223).dimension,
      MixedRowSound directData (223 : Fin 256) i := by
  exact Codes208Data.mixed_rows_code223

end PauliDirectGramDraft.FiniteBlockCertificates
