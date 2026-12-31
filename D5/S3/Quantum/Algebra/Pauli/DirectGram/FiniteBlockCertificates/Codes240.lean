/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code240 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes240.holo_rows_code240
   digest: Exact holo_rows_code240 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode240.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode240.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode241.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode241.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode242.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode242.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode243.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode243.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode244.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode244.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode245.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode245.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode246.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode246.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode247.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode247.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode248.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode248.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode249.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode249.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode250.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode250.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode251.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode251.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode252.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode252.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode253.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode253.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode254.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode254.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.HoloCode255.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes240Data.MixedCode255.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code240 :
    directData.holoMaps[240]!.representative < 5 ∧
    directData.holoMaps[240]!.signs.size =
      directData.holoMaps[240]!.pairNumbers.size ∧
    directData.holoMaps[240]!.pairNumbers.size =
      ((holoCoordinates directData).gram 240).dimension := by
  exact Codes240Data.holo_shape_code240

theorem holo_rows_code240 :
    ∀ i : Fin ((holoCoordinates directData).gram 240).dimension,
      HoloRowSound directData (240 : Fin 256) i := by
  exact Codes240Data.holo_rows_code240

theorem mixed_map_shape_code240 :
    directData.mixedMaps[240]!.representative < 5 ∧
    directData.mixedMaps[240]!.signs.size =
      directData.mixedMaps[240]!.pairNumbers.size ∧
    directData.mixedMaps[240]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 240).dimension := by
  exact Codes240Data.mixed_shape_code240

theorem mixed_rows_code240 :
    ∀ i : Fin ((mixedCoordinates directData).gram 240).dimension,
      MixedRowSound directData (240 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code240

theorem holo_map_shape_code241 :
    directData.holoMaps[241]!.representative < 5 ∧
    directData.holoMaps[241]!.signs.size =
      directData.holoMaps[241]!.pairNumbers.size ∧
    directData.holoMaps[241]!.pairNumbers.size =
      ((holoCoordinates directData).gram 241).dimension := by
  exact Codes240Data.holo_shape_code241

theorem holo_rows_code241 :
    ∀ i : Fin ((holoCoordinates directData).gram 241).dimension,
      HoloRowSound directData (241 : Fin 256) i := by
  exact Codes240Data.holo_rows_code241

theorem mixed_map_shape_code241 :
    directData.mixedMaps[241]!.representative < 5 ∧
    directData.mixedMaps[241]!.signs.size =
      directData.mixedMaps[241]!.pairNumbers.size ∧
    directData.mixedMaps[241]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 241).dimension := by
  exact Codes240Data.mixed_shape_code241

theorem mixed_rows_code241 :
    ∀ i : Fin ((mixedCoordinates directData).gram 241).dimension,
      MixedRowSound directData (241 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code241

theorem holo_map_shape_code242 :
    directData.holoMaps[242]!.representative < 5 ∧
    directData.holoMaps[242]!.signs.size =
      directData.holoMaps[242]!.pairNumbers.size ∧
    directData.holoMaps[242]!.pairNumbers.size =
      ((holoCoordinates directData).gram 242).dimension := by
  exact Codes240Data.holo_shape_code242

theorem holo_rows_code242 :
    ∀ i : Fin ((holoCoordinates directData).gram 242).dimension,
      HoloRowSound directData (242 : Fin 256) i := by
  exact Codes240Data.holo_rows_code242

theorem mixed_map_shape_code242 :
    directData.mixedMaps[242]!.representative < 5 ∧
    directData.mixedMaps[242]!.signs.size =
      directData.mixedMaps[242]!.pairNumbers.size ∧
    directData.mixedMaps[242]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 242).dimension := by
  exact Codes240Data.mixed_shape_code242

theorem mixed_rows_code242 :
    ∀ i : Fin ((mixedCoordinates directData).gram 242).dimension,
      MixedRowSound directData (242 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code242

theorem holo_map_shape_code243 :
    directData.holoMaps[243]!.representative < 5 ∧
    directData.holoMaps[243]!.signs.size =
      directData.holoMaps[243]!.pairNumbers.size ∧
    directData.holoMaps[243]!.pairNumbers.size =
      ((holoCoordinates directData).gram 243).dimension := by
  exact Codes240Data.holo_shape_code243

theorem holo_rows_code243 :
    ∀ i : Fin ((holoCoordinates directData).gram 243).dimension,
      HoloRowSound directData (243 : Fin 256) i := by
  exact Codes240Data.holo_rows_code243

theorem mixed_map_shape_code243 :
    directData.mixedMaps[243]!.representative < 5 ∧
    directData.mixedMaps[243]!.signs.size =
      directData.mixedMaps[243]!.pairNumbers.size ∧
    directData.mixedMaps[243]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 243).dimension := by
  exact Codes240Data.mixed_shape_code243

theorem mixed_rows_code243 :
    ∀ i : Fin ((mixedCoordinates directData).gram 243).dimension,
      MixedRowSound directData (243 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code243

theorem holo_map_shape_code244 :
    directData.holoMaps[244]!.representative < 5 ∧
    directData.holoMaps[244]!.signs.size =
      directData.holoMaps[244]!.pairNumbers.size ∧
    directData.holoMaps[244]!.pairNumbers.size =
      ((holoCoordinates directData).gram 244).dimension := by
  exact Codes240Data.holo_shape_code244

theorem holo_rows_code244 :
    ∀ i : Fin ((holoCoordinates directData).gram 244).dimension,
      HoloRowSound directData (244 : Fin 256) i := by
  exact Codes240Data.holo_rows_code244

theorem mixed_map_shape_code244 :
    directData.mixedMaps[244]!.representative < 5 ∧
    directData.mixedMaps[244]!.signs.size =
      directData.mixedMaps[244]!.pairNumbers.size ∧
    directData.mixedMaps[244]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 244).dimension := by
  exact Codes240Data.mixed_shape_code244

theorem mixed_rows_code244 :
    ∀ i : Fin ((mixedCoordinates directData).gram 244).dimension,
      MixedRowSound directData (244 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code244

theorem holo_map_shape_code245 :
    directData.holoMaps[245]!.representative < 5 ∧
    directData.holoMaps[245]!.signs.size =
      directData.holoMaps[245]!.pairNumbers.size ∧
    directData.holoMaps[245]!.pairNumbers.size =
      ((holoCoordinates directData).gram 245).dimension := by
  exact Codes240Data.holo_shape_code245

theorem holo_rows_code245 :
    ∀ i : Fin ((holoCoordinates directData).gram 245).dimension,
      HoloRowSound directData (245 : Fin 256) i := by
  exact Codes240Data.holo_rows_code245

theorem mixed_map_shape_code245 :
    directData.mixedMaps[245]!.representative < 5 ∧
    directData.mixedMaps[245]!.signs.size =
      directData.mixedMaps[245]!.pairNumbers.size ∧
    directData.mixedMaps[245]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 245).dimension := by
  exact Codes240Data.mixed_shape_code245

theorem mixed_rows_code245 :
    ∀ i : Fin ((mixedCoordinates directData).gram 245).dimension,
      MixedRowSound directData (245 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code245

theorem holo_map_shape_code246 :
    directData.holoMaps[246]!.representative < 5 ∧
    directData.holoMaps[246]!.signs.size =
      directData.holoMaps[246]!.pairNumbers.size ∧
    directData.holoMaps[246]!.pairNumbers.size =
      ((holoCoordinates directData).gram 246).dimension := by
  exact Codes240Data.holo_shape_code246

theorem holo_rows_code246 :
    ∀ i : Fin ((holoCoordinates directData).gram 246).dimension,
      HoloRowSound directData (246 : Fin 256) i := by
  exact Codes240Data.holo_rows_code246

theorem mixed_map_shape_code246 :
    directData.mixedMaps[246]!.representative < 5 ∧
    directData.mixedMaps[246]!.signs.size =
      directData.mixedMaps[246]!.pairNumbers.size ∧
    directData.mixedMaps[246]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 246).dimension := by
  exact Codes240Data.mixed_shape_code246

theorem mixed_rows_code246 :
    ∀ i : Fin ((mixedCoordinates directData).gram 246).dimension,
      MixedRowSound directData (246 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code246

theorem holo_map_shape_code247 :
    directData.holoMaps[247]!.representative < 5 ∧
    directData.holoMaps[247]!.signs.size =
      directData.holoMaps[247]!.pairNumbers.size ∧
    directData.holoMaps[247]!.pairNumbers.size =
      ((holoCoordinates directData).gram 247).dimension := by
  exact Codes240Data.holo_shape_code247

theorem holo_rows_code247 :
    ∀ i : Fin ((holoCoordinates directData).gram 247).dimension,
      HoloRowSound directData (247 : Fin 256) i := by
  exact Codes240Data.holo_rows_code247

theorem mixed_map_shape_code247 :
    directData.mixedMaps[247]!.representative < 5 ∧
    directData.mixedMaps[247]!.signs.size =
      directData.mixedMaps[247]!.pairNumbers.size ∧
    directData.mixedMaps[247]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 247).dimension := by
  exact Codes240Data.mixed_shape_code247

theorem mixed_rows_code247 :
    ∀ i : Fin ((mixedCoordinates directData).gram 247).dimension,
      MixedRowSound directData (247 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code247

theorem holo_map_shape_code248 :
    directData.holoMaps[248]!.representative < 5 ∧
    directData.holoMaps[248]!.signs.size =
      directData.holoMaps[248]!.pairNumbers.size ∧
    directData.holoMaps[248]!.pairNumbers.size =
      ((holoCoordinates directData).gram 248).dimension := by
  exact Codes240Data.holo_shape_code248

theorem holo_rows_code248 :
    ∀ i : Fin ((holoCoordinates directData).gram 248).dimension,
      HoloRowSound directData (248 : Fin 256) i := by
  exact Codes240Data.holo_rows_code248

theorem mixed_map_shape_code248 :
    directData.mixedMaps[248]!.representative < 5 ∧
    directData.mixedMaps[248]!.signs.size =
      directData.mixedMaps[248]!.pairNumbers.size ∧
    directData.mixedMaps[248]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 248).dimension := by
  exact Codes240Data.mixed_shape_code248

theorem mixed_rows_code248 :
    ∀ i : Fin ((mixedCoordinates directData).gram 248).dimension,
      MixedRowSound directData (248 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code248

theorem holo_map_shape_code249 :
    directData.holoMaps[249]!.representative < 5 ∧
    directData.holoMaps[249]!.signs.size =
      directData.holoMaps[249]!.pairNumbers.size ∧
    directData.holoMaps[249]!.pairNumbers.size =
      ((holoCoordinates directData).gram 249).dimension := by
  exact Codes240Data.holo_shape_code249

theorem holo_rows_code249 :
    ∀ i : Fin ((holoCoordinates directData).gram 249).dimension,
      HoloRowSound directData (249 : Fin 256) i := by
  exact Codes240Data.holo_rows_code249

theorem mixed_map_shape_code249 :
    directData.mixedMaps[249]!.representative < 5 ∧
    directData.mixedMaps[249]!.signs.size =
      directData.mixedMaps[249]!.pairNumbers.size ∧
    directData.mixedMaps[249]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 249).dimension := by
  exact Codes240Data.mixed_shape_code249

theorem mixed_rows_code249 :
    ∀ i : Fin ((mixedCoordinates directData).gram 249).dimension,
      MixedRowSound directData (249 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code249

theorem holo_map_shape_code250 :
    directData.holoMaps[250]!.representative < 5 ∧
    directData.holoMaps[250]!.signs.size =
      directData.holoMaps[250]!.pairNumbers.size ∧
    directData.holoMaps[250]!.pairNumbers.size =
      ((holoCoordinates directData).gram 250).dimension := by
  exact Codes240Data.holo_shape_code250

theorem holo_rows_code250 :
    ∀ i : Fin ((holoCoordinates directData).gram 250).dimension,
      HoloRowSound directData (250 : Fin 256) i := by
  exact Codes240Data.holo_rows_code250

theorem mixed_map_shape_code250 :
    directData.mixedMaps[250]!.representative < 5 ∧
    directData.mixedMaps[250]!.signs.size =
      directData.mixedMaps[250]!.pairNumbers.size ∧
    directData.mixedMaps[250]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 250).dimension := by
  exact Codes240Data.mixed_shape_code250

theorem mixed_rows_code250 :
    ∀ i : Fin ((mixedCoordinates directData).gram 250).dimension,
      MixedRowSound directData (250 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code250

theorem holo_map_shape_code251 :
    directData.holoMaps[251]!.representative < 5 ∧
    directData.holoMaps[251]!.signs.size =
      directData.holoMaps[251]!.pairNumbers.size ∧
    directData.holoMaps[251]!.pairNumbers.size =
      ((holoCoordinates directData).gram 251).dimension := by
  exact Codes240Data.holo_shape_code251

theorem holo_rows_code251 :
    ∀ i : Fin ((holoCoordinates directData).gram 251).dimension,
      HoloRowSound directData (251 : Fin 256) i := by
  exact Codes240Data.holo_rows_code251

theorem mixed_map_shape_code251 :
    directData.mixedMaps[251]!.representative < 5 ∧
    directData.mixedMaps[251]!.signs.size =
      directData.mixedMaps[251]!.pairNumbers.size ∧
    directData.mixedMaps[251]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 251).dimension := by
  exact Codes240Data.mixed_shape_code251

theorem mixed_rows_code251 :
    ∀ i : Fin ((mixedCoordinates directData).gram 251).dimension,
      MixedRowSound directData (251 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code251

theorem holo_map_shape_code252 :
    directData.holoMaps[252]!.representative < 5 ∧
    directData.holoMaps[252]!.signs.size =
      directData.holoMaps[252]!.pairNumbers.size ∧
    directData.holoMaps[252]!.pairNumbers.size =
      ((holoCoordinates directData).gram 252).dimension := by
  exact Codes240Data.holo_shape_code252

theorem holo_rows_code252 :
    ∀ i : Fin ((holoCoordinates directData).gram 252).dimension,
      HoloRowSound directData (252 : Fin 256) i := by
  exact Codes240Data.holo_rows_code252

theorem mixed_map_shape_code252 :
    directData.mixedMaps[252]!.representative < 5 ∧
    directData.mixedMaps[252]!.signs.size =
      directData.mixedMaps[252]!.pairNumbers.size ∧
    directData.mixedMaps[252]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 252).dimension := by
  exact Codes240Data.mixed_shape_code252

theorem mixed_rows_code252 :
    ∀ i : Fin ((mixedCoordinates directData).gram 252).dimension,
      MixedRowSound directData (252 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code252

theorem holo_map_shape_code253 :
    directData.holoMaps[253]!.representative < 5 ∧
    directData.holoMaps[253]!.signs.size =
      directData.holoMaps[253]!.pairNumbers.size ∧
    directData.holoMaps[253]!.pairNumbers.size =
      ((holoCoordinates directData).gram 253).dimension := by
  exact Codes240Data.holo_shape_code253

theorem holo_rows_code253 :
    ∀ i : Fin ((holoCoordinates directData).gram 253).dimension,
      HoloRowSound directData (253 : Fin 256) i := by
  exact Codes240Data.holo_rows_code253

theorem mixed_map_shape_code253 :
    directData.mixedMaps[253]!.representative < 5 ∧
    directData.mixedMaps[253]!.signs.size =
      directData.mixedMaps[253]!.pairNumbers.size ∧
    directData.mixedMaps[253]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 253).dimension := by
  exact Codes240Data.mixed_shape_code253

theorem mixed_rows_code253 :
    ∀ i : Fin ((mixedCoordinates directData).gram 253).dimension,
      MixedRowSound directData (253 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code253

theorem holo_map_shape_code254 :
    directData.holoMaps[254]!.representative < 5 ∧
    directData.holoMaps[254]!.signs.size =
      directData.holoMaps[254]!.pairNumbers.size ∧
    directData.holoMaps[254]!.pairNumbers.size =
      ((holoCoordinates directData).gram 254).dimension := by
  exact Codes240Data.holo_shape_code254

theorem holo_rows_code254 :
    ∀ i : Fin ((holoCoordinates directData).gram 254).dimension,
      HoloRowSound directData (254 : Fin 256) i := by
  exact Codes240Data.holo_rows_code254

theorem mixed_map_shape_code254 :
    directData.mixedMaps[254]!.representative < 5 ∧
    directData.mixedMaps[254]!.signs.size =
      directData.mixedMaps[254]!.pairNumbers.size ∧
    directData.mixedMaps[254]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 254).dimension := by
  exact Codes240Data.mixed_shape_code254

theorem mixed_rows_code254 :
    ∀ i : Fin ((mixedCoordinates directData).gram 254).dimension,
      MixedRowSound directData (254 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code254

theorem holo_map_shape_code255 :
    directData.holoMaps[255]!.representative < 5 ∧
    directData.holoMaps[255]!.signs.size =
      directData.holoMaps[255]!.pairNumbers.size ∧
    directData.holoMaps[255]!.pairNumbers.size =
      ((holoCoordinates directData).gram 255).dimension := by
  exact Codes240Data.holo_shape_code255

theorem holo_rows_code255 :
    ∀ i : Fin ((holoCoordinates directData).gram 255).dimension,
      HoloRowSound directData (255 : Fin 256) i := by
  exact Codes240Data.holo_rows_code255

theorem mixed_map_shape_code255 :
    directData.mixedMaps[255]!.representative < 5 ∧
    directData.mixedMaps[255]!.signs.size =
      directData.mixedMaps[255]!.pairNumbers.size ∧
    directData.mixedMaps[255]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 255).dimension := by
  exact Codes240Data.mixed_shape_code255

theorem mixed_rows_code255 :
    ∀ i : Fin ((mixedCoordinates directData).gram 255).dimension,
      MixedRowSound directData (255 : Fin 256) i := by
  exact Codes240Data.mixed_rows_code255

end PauliDirectGramDraft.FiniteBlockCertificates
