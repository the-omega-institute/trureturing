/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code224 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes224.holo_rows_code224
   digest: Exact holo_rows_code224 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode224.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode224.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode225.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode225.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode226.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode226.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode227.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode227.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode228.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode228.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode229.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode229.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode230.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode230.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode231.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode231.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode232.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode232.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode233.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode233.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode234.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode234.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode235.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode235.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode236.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode236.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode237.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode237.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode238.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode238.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.HoloCode239.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes224Data.MixedCode239.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code224 :
    directData.holoMaps[224]!.representative < 5 ∧
    directData.holoMaps[224]!.signs.size =
      directData.holoMaps[224]!.pairNumbers.size ∧
    directData.holoMaps[224]!.pairNumbers.size =
      ((holoCoordinates directData).gram 224).dimension := by
  exact Codes224Data.holo_shape_code224

theorem holo_rows_code224 :
    ∀ i : Fin ((holoCoordinates directData).gram 224).dimension,
      HoloRowSound directData (224 : Fin 256) i := by
  exact Codes224Data.holo_rows_code224

theorem mixed_map_shape_code224 :
    directData.mixedMaps[224]!.representative < 5 ∧
    directData.mixedMaps[224]!.signs.size =
      directData.mixedMaps[224]!.pairNumbers.size ∧
    directData.mixedMaps[224]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 224).dimension := by
  exact Codes224Data.mixed_shape_code224

theorem mixed_rows_code224 :
    ∀ i : Fin ((mixedCoordinates directData).gram 224).dimension,
      MixedRowSound directData (224 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code224

theorem holo_map_shape_code225 :
    directData.holoMaps[225]!.representative < 5 ∧
    directData.holoMaps[225]!.signs.size =
      directData.holoMaps[225]!.pairNumbers.size ∧
    directData.holoMaps[225]!.pairNumbers.size =
      ((holoCoordinates directData).gram 225).dimension := by
  exact Codes224Data.holo_shape_code225

theorem holo_rows_code225 :
    ∀ i : Fin ((holoCoordinates directData).gram 225).dimension,
      HoloRowSound directData (225 : Fin 256) i := by
  exact Codes224Data.holo_rows_code225

theorem mixed_map_shape_code225 :
    directData.mixedMaps[225]!.representative < 5 ∧
    directData.mixedMaps[225]!.signs.size =
      directData.mixedMaps[225]!.pairNumbers.size ∧
    directData.mixedMaps[225]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 225).dimension := by
  exact Codes224Data.mixed_shape_code225

theorem mixed_rows_code225 :
    ∀ i : Fin ((mixedCoordinates directData).gram 225).dimension,
      MixedRowSound directData (225 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code225

theorem holo_map_shape_code226 :
    directData.holoMaps[226]!.representative < 5 ∧
    directData.holoMaps[226]!.signs.size =
      directData.holoMaps[226]!.pairNumbers.size ∧
    directData.holoMaps[226]!.pairNumbers.size =
      ((holoCoordinates directData).gram 226).dimension := by
  exact Codes224Data.holo_shape_code226

theorem holo_rows_code226 :
    ∀ i : Fin ((holoCoordinates directData).gram 226).dimension,
      HoloRowSound directData (226 : Fin 256) i := by
  exact Codes224Data.holo_rows_code226

theorem mixed_map_shape_code226 :
    directData.mixedMaps[226]!.representative < 5 ∧
    directData.mixedMaps[226]!.signs.size =
      directData.mixedMaps[226]!.pairNumbers.size ∧
    directData.mixedMaps[226]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 226).dimension := by
  exact Codes224Data.mixed_shape_code226

theorem mixed_rows_code226 :
    ∀ i : Fin ((mixedCoordinates directData).gram 226).dimension,
      MixedRowSound directData (226 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code226

theorem holo_map_shape_code227 :
    directData.holoMaps[227]!.representative < 5 ∧
    directData.holoMaps[227]!.signs.size =
      directData.holoMaps[227]!.pairNumbers.size ∧
    directData.holoMaps[227]!.pairNumbers.size =
      ((holoCoordinates directData).gram 227).dimension := by
  exact Codes224Data.holo_shape_code227

theorem holo_rows_code227 :
    ∀ i : Fin ((holoCoordinates directData).gram 227).dimension,
      HoloRowSound directData (227 : Fin 256) i := by
  exact Codes224Data.holo_rows_code227

theorem mixed_map_shape_code227 :
    directData.mixedMaps[227]!.representative < 5 ∧
    directData.mixedMaps[227]!.signs.size =
      directData.mixedMaps[227]!.pairNumbers.size ∧
    directData.mixedMaps[227]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 227).dimension := by
  exact Codes224Data.mixed_shape_code227

theorem mixed_rows_code227 :
    ∀ i : Fin ((mixedCoordinates directData).gram 227).dimension,
      MixedRowSound directData (227 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code227

theorem holo_map_shape_code228 :
    directData.holoMaps[228]!.representative < 5 ∧
    directData.holoMaps[228]!.signs.size =
      directData.holoMaps[228]!.pairNumbers.size ∧
    directData.holoMaps[228]!.pairNumbers.size =
      ((holoCoordinates directData).gram 228).dimension := by
  exact Codes224Data.holo_shape_code228

theorem holo_rows_code228 :
    ∀ i : Fin ((holoCoordinates directData).gram 228).dimension,
      HoloRowSound directData (228 : Fin 256) i := by
  exact Codes224Data.holo_rows_code228

theorem mixed_map_shape_code228 :
    directData.mixedMaps[228]!.representative < 5 ∧
    directData.mixedMaps[228]!.signs.size =
      directData.mixedMaps[228]!.pairNumbers.size ∧
    directData.mixedMaps[228]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 228).dimension := by
  exact Codes224Data.mixed_shape_code228

theorem mixed_rows_code228 :
    ∀ i : Fin ((mixedCoordinates directData).gram 228).dimension,
      MixedRowSound directData (228 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code228

theorem holo_map_shape_code229 :
    directData.holoMaps[229]!.representative < 5 ∧
    directData.holoMaps[229]!.signs.size =
      directData.holoMaps[229]!.pairNumbers.size ∧
    directData.holoMaps[229]!.pairNumbers.size =
      ((holoCoordinates directData).gram 229).dimension := by
  exact Codes224Data.holo_shape_code229

theorem holo_rows_code229 :
    ∀ i : Fin ((holoCoordinates directData).gram 229).dimension,
      HoloRowSound directData (229 : Fin 256) i := by
  exact Codes224Data.holo_rows_code229

theorem mixed_map_shape_code229 :
    directData.mixedMaps[229]!.representative < 5 ∧
    directData.mixedMaps[229]!.signs.size =
      directData.mixedMaps[229]!.pairNumbers.size ∧
    directData.mixedMaps[229]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 229).dimension := by
  exact Codes224Data.mixed_shape_code229

theorem mixed_rows_code229 :
    ∀ i : Fin ((mixedCoordinates directData).gram 229).dimension,
      MixedRowSound directData (229 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code229

theorem holo_map_shape_code230 :
    directData.holoMaps[230]!.representative < 5 ∧
    directData.holoMaps[230]!.signs.size =
      directData.holoMaps[230]!.pairNumbers.size ∧
    directData.holoMaps[230]!.pairNumbers.size =
      ((holoCoordinates directData).gram 230).dimension := by
  exact Codes224Data.holo_shape_code230

theorem holo_rows_code230 :
    ∀ i : Fin ((holoCoordinates directData).gram 230).dimension,
      HoloRowSound directData (230 : Fin 256) i := by
  exact Codes224Data.holo_rows_code230

theorem mixed_map_shape_code230 :
    directData.mixedMaps[230]!.representative < 5 ∧
    directData.mixedMaps[230]!.signs.size =
      directData.mixedMaps[230]!.pairNumbers.size ∧
    directData.mixedMaps[230]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 230).dimension := by
  exact Codes224Data.mixed_shape_code230

theorem mixed_rows_code230 :
    ∀ i : Fin ((mixedCoordinates directData).gram 230).dimension,
      MixedRowSound directData (230 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code230

theorem holo_map_shape_code231 :
    directData.holoMaps[231]!.representative < 5 ∧
    directData.holoMaps[231]!.signs.size =
      directData.holoMaps[231]!.pairNumbers.size ∧
    directData.holoMaps[231]!.pairNumbers.size =
      ((holoCoordinates directData).gram 231).dimension := by
  exact Codes224Data.holo_shape_code231

theorem holo_rows_code231 :
    ∀ i : Fin ((holoCoordinates directData).gram 231).dimension,
      HoloRowSound directData (231 : Fin 256) i := by
  exact Codes224Data.holo_rows_code231

theorem mixed_map_shape_code231 :
    directData.mixedMaps[231]!.representative < 5 ∧
    directData.mixedMaps[231]!.signs.size =
      directData.mixedMaps[231]!.pairNumbers.size ∧
    directData.mixedMaps[231]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 231).dimension := by
  exact Codes224Data.mixed_shape_code231

theorem mixed_rows_code231 :
    ∀ i : Fin ((mixedCoordinates directData).gram 231).dimension,
      MixedRowSound directData (231 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code231

theorem holo_map_shape_code232 :
    directData.holoMaps[232]!.representative < 5 ∧
    directData.holoMaps[232]!.signs.size =
      directData.holoMaps[232]!.pairNumbers.size ∧
    directData.holoMaps[232]!.pairNumbers.size =
      ((holoCoordinates directData).gram 232).dimension := by
  exact Codes224Data.holo_shape_code232

theorem holo_rows_code232 :
    ∀ i : Fin ((holoCoordinates directData).gram 232).dimension,
      HoloRowSound directData (232 : Fin 256) i := by
  exact Codes224Data.holo_rows_code232

theorem mixed_map_shape_code232 :
    directData.mixedMaps[232]!.representative < 5 ∧
    directData.mixedMaps[232]!.signs.size =
      directData.mixedMaps[232]!.pairNumbers.size ∧
    directData.mixedMaps[232]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 232).dimension := by
  exact Codes224Data.mixed_shape_code232

theorem mixed_rows_code232 :
    ∀ i : Fin ((mixedCoordinates directData).gram 232).dimension,
      MixedRowSound directData (232 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code232

theorem holo_map_shape_code233 :
    directData.holoMaps[233]!.representative < 5 ∧
    directData.holoMaps[233]!.signs.size =
      directData.holoMaps[233]!.pairNumbers.size ∧
    directData.holoMaps[233]!.pairNumbers.size =
      ((holoCoordinates directData).gram 233).dimension := by
  exact Codes224Data.holo_shape_code233

theorem holo_rows_code233 :
    ∀ i : Fin ((holoCoordinates directData).gram 233).dimension,
      HoloRowSound directData (233 : Fin 256) i := by
  exact Codes224Data.holo_rows_code233

theorem mixed_map_shape_code233 :
    directData.mixedMaps[233]!.representative < 5 ∧
    directData.mixedMaps[233]!.signs.size =
      directData.mixedMaps[233]!.pairNumbers.size ∧
    directData.mixedMaps[233]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 233).dimension := by
  exact Codes224Data.mixed_shape_code233

theorem mixed_rows_code233 :
    ∀ i : Fin ((mixedCoordinates directData).gram 233).dimension,
      MixedRowSound directData (233 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code233

theorem holo_map_shape_code234 :
    directData.holoMaps[234]!.representative < 5 ∧
    directData.holoMaps[234]!.signs.size =
      directData.holoMaps[234]!.pairNumbers.size ∧
    directData.holoMaps[234]!.pairNumbers.size =
      ((holoCoordinates directData).gram 234).dimension := by
  exact Codes224Data.holo_shape_code234

theorem holo_rows_code234 :
    ∀ i : Fin ((holoCoordinates directData).gram 234).dimension,
      HoloRowSound directData (234 : Fin 256) i := by
  exact Codes224Data.holo_rows_code234

theorem mixed_map_shape_code234 :
    directData.mixedMaps[234]!.representative < 5 ∧
    directData.mixedMaps[234]!.signs.size =
      directData.mixedMaps[234]!.pairNumbers.size ∧
    directData.mixedMaps[234]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 234).dimension := by
  exact Codes224Data.mixed_shape_code234

theorem mixed_rows_code234 :
    ∀ i : Fin ((mixedCoordinates directData).gram 234).dimension,
      MixedRowSound directData (234 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code234

theorem holo_map_shape_code235 :
    directData.holoMaps[235]!.representative < 5 ∧
    directData.holoMaps[235]!.signs.size =
      directData.holoMaps[235]!.pairNumbers.size ∧
    directData.holoMaps[235]!.pairNumbers.size =
      ((holoCoordinates directData).gram 235).dimension := by
  exact Codes224Data.holo_shape_code235

theorem holo_rows_code235 :
    ∀ i : Fin ((holoCoordinates directData).gram 235).dimension,
      HoloRowSound directData (235 : Fin 256) i := by
  exact Codes224Data.holo_rows_code235

theorem mixed_map_shape_code235 :
    directData.mixedMaps[235]!.representative < 5 ∧
    directData.mixedMaps[235]!.signs.size =
      directData.mixedMaps[235]!.pairNumbers.size ∧
    directData.mixedMaps[235]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 235).dimension := by
  exact Codes224Data.mixed_shape_code235

theorem mixed_rows_code235 :
    ∀ i : Fin ((mixedCoordinates directData).gram 235).dimension,
      MixedRowSound directData (235 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code235

theorem holo_map_shape_code236 :
    directData.holoMaps[236]!.representative < 5 ∧
    directData.holoMaps[236]!.signs.size =
      directData.holoMaps[236]!.pairNumbers.size ∧
    directData.holoMaps[236]!.pairNumbers.size =
      ((holoCoordinates directData).gram 236).dimension := by
  exact Codes224Data.holo_shape_code236

theorem holo_rows_code236 :
    ∀ i : Fin ((holoCoordinates directData).gram 236).dimension,
      HoloRowSound directData (236 : Fin 256) i := by
  exact Codes224Data.holo_rows_code236

theorem mixed_map_shape_code236 :
    directData.mixedMaps[236]!.representative < 5 ∧
    directData.mixedMaps[236]!.signs.size =
      directData.mixedMaps[236]!.pairNumbers.size ∧
    directData.mixedMaps[236]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 236).dimension := by
  exact Codes224Data.mixed_shape_code236

theorem mixed_rows_code236 :
    ∀ i : Fin ((mixedCoordinates directData).gram 236).dimension,
      MixedRowSound directData (236 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code236

theorem holo_map_shape_code237 :
    directData.holoMaps[237]!.representative < 5 ∧
    directData.holoMaps[237]!.signs.size =
      directData.holoMaps[237]!.pairNumbers.size ∧
    directData.holoMaps[237]!.pairNumbers.size =
      ((holoCoordinates directData).gram 237).dimension := by
  exact Codes224Data.holo_shape_code237

theorem holo_rows_code237 :
    ∀ i : Fin ((holoCoordinates directData).gram 237).dimension,
      HoloRowSound directData (237 : Fin 256) i := by
  exact Codes224Data.holo_rows_code237

theorem mixed_map_shape_code237 :
    directData.mixedMaps[237]!.representative < 5 ∧
    directData.mixedMaps[237]!.signs.size =
      directData.mixedMaps[237]!.pairNumbers.size ∧
    directData.mixedMaps[237]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 237).dimension := by
  exact Codes224Data.mixed_shape_code237

theorem mixed_rows_code237 :
    ∀ i : Fin ((mixedCoordinates directData).gram 237).dimension,
      MixedRowSound directData (237 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code237

theorem holo_map_shape_code238 :
    directData.holoMaps[238]!.representative < 5 ∧
    directData.holoMaps[238]!.signs.size =
      directData.holoMaps[238]!.pairNumbers.size ∧
    directData.holoMaps[238]!.pairNumbers.size =
      ((holoCoordinates directData).gram 238).dimension := by
  exact Codes224Data.holo_shape_code238

theorem holo_rows_code238 :
    ∀ i : Fin ((holoCoordinates directData).gram 238).dimension,
      HoloRowSound directData (238 : Fin 256) i := by
  exact Codes224Data.holo_rows_code238

theorem mixed_map_shape_code238 :
    directData.mixedMaps[238]!.representative < 5 ∧
    directData.mixedMaps[238]!.signs.size =
      directData.mixedMaps[238]!.pairNumbers.size ∧
    directData.mixedMaps[238]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 238).dimension := by
  exact Codes224Data.mixed_shape_code238

theorem mixed_rows_code238 :
    ∀ i : Fin ((mixedCoordinates directData).gram 238).dimension,
      MixedRowSound directData (238 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code238

theorem holo_map_shape_code239 :
    directData.holoMaps[239]!.representative < 5 ∧
    directData.holoMaps[239]!.signs.size =
      directData.holoMaps[239]!.pairNumbers.size ∧
    directData.holoMaps[239]!.pairNumbers.size =
      ((holoCoordinates directData).gram 239).dimension := by
  exact Codes224Data.holo_shape_code239

theorem holo_rows_code239 :
    ∀ i : Fin ((holoCoordinates directData).gram 239).dimension,
      HoloRowSound directData (239 : Fin 256) i := by
  exact Codes224Data.holo_rows_code239

theorem mixed_map_shape_code239 :
    directData.mixedMaps[239]!.representative < 5 ∧
    directData.mixedMaps[239]!.signs.size =
      directData.mixedMaps[239]!.pairNumbers.size ∧
    directData.mixedMaps[239]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 239).dimension := by
  exact Codes224Data.mixed_shape_code239

theorem mixed_rows_code239 :
    ∀ i : Fin ((mixedCoordinates directData).gram 239).dimension,
      MixedRowSound directData (239 : Fin 256) i := by
  exact Codes224Data.mixed_rows_code239

end PauliDirectGramDraft.FiniteBlockCertificates
