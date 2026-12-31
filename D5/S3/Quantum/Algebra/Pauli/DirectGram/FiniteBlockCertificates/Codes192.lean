/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code192 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes192.holo_rows_code192
   digest: Exact holo_rows_code192 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode192.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode192.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode193.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode193.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode194.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode194.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode195.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode195.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode196.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode196.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode197.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode197.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode198.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode198.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode199.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode199.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode200.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode200.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode201.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode201.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode202.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode202.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode203.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode203.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode204.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode204.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode205.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode205.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode206.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode206.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.HoloCode207.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes192Data.MixedCode207.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code192 :
    directData.holoMaps[192]!.representative < 5 ∧
    directData.holoMaps[192]!.signs.size =
      directData.holoMaps[192]!.pairNumbers.size ∧
    directData.holoMaps[192]!.pairNumbers.size =
      ((holoCoordinates directData).gram 192).dimension := by
  exact Codes192Data.holo_shape_code192

theorem holo_rows_code192 :
    ∀ i : Fin ((holoCoordinates directData).gram 192).dimension,
      HoloRowSound directData (192 : Fin 256) i := by
  exact Codes192Data.holo_rows_code192

theorem mixed_map_shape_code192 :
    directData.mixedMaps[192]!.representative < 5 ∧
    directData.mixedMaps[192]!.signs.size =
      directData.mixedMaps[192]!.pairNumbers.size ∧
    directData.mixedMaps[192]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 192).dimension := by
  exact Codes192Data.mixed_shape_code192

theorem mixed_rows_code192 :
    ∀ i : Fin ((mixedCoordinates directData).gram 192).dimension,
      MixedRowSound directData (192 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code192

theorem holo_map_shape_code193 :
    directData.holoMaps[193]!.representative < 5 ∧
    directData.holoMaps[193]!.signs.size =
      directData.holoMaps[193]!.pairNumbers.size ∧
    directData.holoMaps[193]!.pairNumbers.size =
      ((holoCoordinates directData).gram 193).dimension := by
  exact Codes192Data.holo_shape_code193

theorem holo_rows_code193 :
    ∀ i : Fin ((holoCoordinates directData).gram 193).dimension,
      HoloRowSound directData (193 : Fin 256) i := by
  exact Codes192Data.holo_rows_code193

theorem mixed_map_shape_code193 :
    directData.mixedMaps[193]!.representative < 5 ∧
    directData.mixedMaps[193]!.signs.size =
      directData.mixedMaps[193]!.pairNumbers.size ∧
    directData.mixedMaps[193]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 193).dimension := by
  exact Codes192Data.mixed_shape_code193

theorem mixed_rows_code193 :
    ∀ i : Fin ((mixedCoordinates directData).gram 193).dimension,
      MixedRowSound directData (193 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code193

theorem holo_map_shape_code194 :
    directData.holoMaps[194]!.representative < 5 ∧
    directData.holoMaps[194]!.signs.size =
      directData.holoMaps[194]!.pairNumbers.size ∧
    directData.holoMaps[194]!.pairNumbers.size =
      ((holoCoordinates directData).gram 194).dimension := by
  exact Codes192Data.holo_shape_code194

theorem holo_rows_code194 :
    ∀ i : Fin ((holoCoordinates directData).gram 194).dimension,
      HoloRowSound directData (194 : Fin 256) i := by
  exact Codes192Data.holo_rows_code194

theorem mixed_map_shape_code194 :
    directData.mixedMaps[194]!.representative < 5 ∧
    directData.mixedMaps[194]!.signs.size =
      directData.mixedMaps[194]!.pairNumbers.size ∧
    directData.mixedMaps[194]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 194).dimension := by
  exact Codes192Data.mixed_shape_code194

theorem mixed_rows_code194 :
    ∀ i : Fin ((mixedCoordinates directData).gram 194).dimension,
      MixedRowSound directData (194 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code194

theorem holo_map_shape_code195 :
    directData.holoMaps[195]!.representative < 5 ∧
    directData.holoMaps[195]!.signs.size =
      directData.holoMaps[195]!.pairNumbers.size ∧
    directData.holoMaps[195]!.pairNumbers.size =
      ((holoCoordinates directData).gram 195).dimension := by
  exact Codes192Data.holo_shape_code195

theorem holo_rows_code195 :
    ∀ i : Fin ((holoCoordinates directData).gram 195).dimension,
      HoloRowSound directData (195 : Fin 256) i := by
  exact Codes192Data.holo_rows_code195

theorem mixed_map_shape_code195 :
    directData.mixedMaps[195]!.representative < 5 ∧
    directData.mixedMaps[195]!.signs.size =
      directData.mixedMaps[195]!.pairNumbers.size ∧
    directData.mixedMaps[195]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 195).dimension := by
  exact Codes192Data.mixed_shape_code195

theorem mixed_rows_code195 :
    ∀ i : Fin ((mixedCoordinates directData).gram 195).dimension,
      MixedRowSound directData (195 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code195

theorem holo_map_shape_code196 :
    directData.holoMaps[196]!.representative < 5 ∧
    directData.holoMaps[196]!.signs.size =
      directData.holoMaps[196]!.pairNumbers.size ∧
    directData.holoMaps[196]!.pairNumbers.size =
      ((holoCoordinates directData).gram 196).dimension := by
  exact Codes192Data.holo_shape_code196

theorem holo_rows_code196 :
    ∀ i : Fin ((holoCoordinates directData).gram 196).dimension,
      HoloRowSound directData (196 : Fin 256) i := by
  exact Codes192Data.holo_rows_code196

theorem mixed_map_shape_code196 :
    directData.mixedMaps[196]!.representative < 5 ∧
    directData.mixedMaps[196]!.signs.size =
      directData.mixedMaps[196]!.pairNumbers.size ∧
    directData.mixedMaps[196]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 196).dimension := by
  exact Codes192Data.mixed_shape_code196

theorem mixed_rows_code196 :
    ∀ i : Fin ((mixedCoordinates directData).gram 196).dimension,
      MixedRowSound directData (196 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code196

theorem holo_map_shape_code197 :
    directData.holoMaps[197]!.representative < 5 ∧
    directData.holoMaps[197]!.signs.size =
      directData.holoMaps[197]!.pairNumbers.size ∧
    directData.holoMaps[197]!.pairNumbers.size =
      ((holoCoordinates directData).gram 197).dimension := by
  exact Codes192Data.holo_shape_code197

theorem holo_rows_code197 :
    ∀ i : Fin ((holoCoordinates directData).gram 197).dimension,
      HoloRowSound directData (197 : Fin 256) i := by
  exact Codes192Data.holo_rows_code197

theorem mixed_map_shape_code197 :
    directData.mixedMaps[197]!.representative < 5 ∧
    directData.mixedMaps[197]!.signs.size =
      directData.mixedMaps[197]!.pairNumbers.size ∧
    directData.mixedMaps[197]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 197).dimension := by
  exact Codes192Data.mixed_shape_code197

theorem mixed_rows_code197 :
    ∀ i : Fin ((mixedCoordinates directData).gram 197).dimension,
      MixedRowSound directData (197 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code197

theorem holo_map_shape_code198 :
    directData.holoMaps[198]!.representative < 5 ∧
    directData.holoMaps[198]!.signs.size =
      directData.holoMaps[198]!.pairNumbers.size ∧
    directData.holoMaps[198]!.pairNumbers.size =
      ((holoCoordinates directData).gram 198).dimension := by
  exact Codes192Data.holo_shape_code198

theorem holo_rows_code198 :
    ∀ i : Fin ((holoCoordinates directData).gram 198).dimension,
      HoloRowSound directData (198 : Fin 256) i := by
  exact Codes192Data.holo_rows_code198

theorem mixed_map_shape_code198 :
    directData.mixedMaps[198]!.representative < 5 ∧
    directData.mixedMaps[198]!.signs.size =
      directData.mixedMaps[198]!.pairNumbers.size ∧
    directData.mixedMaps[198]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 198).dimension := by
  exact Codes192Data.mixed_shape_code198

theorem mixed_rows_code198 :
    ∀ i : Fin ((mixedCoordinates directData).gram 198).dimension,
      MixedRowSound directData (198 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code198

theorem holo_map_shape_code199 :
    directData.holoMaps[199]!.representative < 5 ∧
    directData.holoMaps[199]!.signs.size =
      directData.holoMaps[199]!.pairNumbers.size ∧
    directData.holoMaps[199]!.pairNumbers.size =
      ((holoCoordinates directData).gram 199).dimension := by
  exact Codes192Data.holo_shape_code199

theorem holo_rows_code199 :
    ∀ i : Fin ((holoCoordinates directData).gram 199).dimension,
      HoloRowSound directData (199 : Fin 256) i := by
  exact Codes192Data.holo_rows_code199

theorem mixed_map_shape_code199 :
    directData.mixedMaps[199]!.representative < 5 ∧
    directData.mixedMaps[199]!.signs.size =
      directData.mixedMaps[199]!.pairNumbers.size ∧
    directData.mixedMaps[199]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 199).dimension := by
  exact Codes192Data.mixed_shape_code199

theorem mixed_rows_code199 :
    ∀ i : Fin ((mixedCoordinates directData).gram 199).dimension,
      MixedRowSound directData (199 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code199

theorem holo_map_shape_code200 :
    directData.holoMaps[200]!.representative < 5 ∧
    directData.holoMaps[200]!.signs.size =
      directData.holoMaps[200]!.pairNumbers.size ∧
    directData.holoMaps[200]!.pairNumbers.size =
      ((holoCoordinates directData).gram 200).dimension := by
  exact Codes192Data.holo_shape_code200

theorem holo_rows_code200 :
    ∀ i : Fin ((holoCoordinates directData).gram 200).dimension,
      HoloRowSound directData (200 : Fin 256) i := by
  exact Codes192Data.holo_rows_code200

theorem mixed_map_shape_code200 :
    directData.mixedMaps[200]!.representative < 5 ∧
    directData.mixedMaps[200]!.signs.size =
      directData.mixedMaps[200]!.pairNumbers.size ∧
    directData.mixedMaps[200]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 200).dimension := by
  exact Codes192Data.mixed_shape_code200

theorem mixed_rows_code200 :
    ∀ i : Fin ((mixedCoordinates directData).gram 200).dimension,
      MixedRowSound directData (200 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code200

theorem holo_map_shape_code201 :
    directData.holoMaps[201]!.representative < 5 ∧
    directData.holoMaps[201]!.signs.size =
      directData.holoMaps[201]!.pairNumbers.size ∧
    directData.holoMaps[201]!.pairNumbers.size =
      ((holoCoordinates directData).gram 201).dimension := by
  exact Codes192Data.holo_shape_code201

theorem holo_rows_code201 :
    ∀ i : Fin ((holoCoordinates directData).gram 201).dimension,
      HoloRowSound directData (201 : Fin 256) i := by
  exact Codes192Data.holo_rows_code201

theorem mixed_map_shape_code201 :
    directData.mixedMaps[201]!.representative < 5 ∧
    directData.mixedMaps[201]!.signs.size =
      directData.mixedMaps[201]!.pairNumbers.size ∧
    directData.mixedMaps[201]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 201).dimension := by
  exact Codes192Data.mixed_shape_code201

theorem mixed_rows_code201 :
    ∀ i : Fin ((mixedCoordinates directData).gram 201).dimension,
      MixedRowSound directData (201 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code201

theorem holo_map_shape_code202 :
    directData.holoMaps[202]!.representative < 5 ∧
    directData.holoMaps[202]!.signs.size =
      directData.holoMaps[202]!.pairNumbers.size ∧
    directData.holoMaps[202]!.pairNumbers.size =
      ((holoCoordinates directData).gram 202).dimension := by
  exact Codes192Data.holo_shape_code202

theorem holo_rows_code202 :
    ∀ i : Fin ((holoCoordinates directData).gram 202).dimension,
      HoloRowSound directData (202 : Fin 256) i := by
  exact Codes192Data.holo_rows_code202

theorem mixed_map_shape_code202 :
    directData.mixedMaps[202]!.representative < 5 ∧
    directData.mixedMaps[202]!.signs.size =
      directData.mixedMaps[202]!.pairNumbers.size ∧
    directData.mixedMaps[202]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 202).dimension := by
  exact Codes192Data.mixed_shape_code202

theorem mixed_rows_code202 :
    ∀ i : Fin ((mixedCoordinates directData).gram 202).dimension,
      MixedRowSound directData (202 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code202

theorem holo_map_shape_code203 :
    directData.holoMaps[203]!.representative < 5 ∧
    directData.holoMaps[203]!.signs.size =
      directData.holoMaps[203]!.pairNumbers.size ∧
    directData.holoMaps[203]!.pairNumbers.size =
      ((holoCoordinates directData).gram 203).dimension := by
  exact Codes192Data.holo_shape_code203

theorem holo_rows_code203 :
    ∀ i : Fin ((holoCoordinates directData).gram 203).dimension,
      HoloRowSound directData (203 : Fin 256) i := by
  exact Codes192Data.holo_rows_code203

theorem mixed_map_shape_code203 :
    directData.mixedMaps[203]!.representative < 5 ∧
    directData.mixedMaps[203]!.signs.size =
      directData.mixedMaps[203]!.pairNumbers.size ∧
    directData.mixedMaps[203]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 203).dimension := by
  exact Codes192Data.mixed_shape_code203

theorem mixed_rows_code203 :
    ∀ i : Fin ((mixedCoordinates directData).gram 203).dimension,
      MixedRowSound directData (203 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code203

theorem holo_map_shape_code204 :
    directData.holoMaps[204]!.representative < 5 ∧
    directData.holoMaps[204]!.signs.size =
      directData.holoMaps[204]!.pairNumbers.size ∧
    directData.holoMaps[204]!.pairNumbers.size =
      ((holoCoordinates directData).gram 204).dimension := by
  exact Codes192Data.holo_shape_code204

theorem holo_rows_code204 :
    ∀ i : Fin ((holoCoordinates directData).gram 204).dimension,
      HoloRowSound directData (204 : Fin 256) i := by
  exact Codes192Data.holo_rows_code204

theorem mixed_map_shape_code204 :
    directData.mixedMaps[204]!.representative < 5 ∧
    directData.mixedMaps[204]!.signs.size =
      directData.mixedMaps[204]!.pairNumbers.size ∧
    directData.mixedMaps[204]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 204).dimension := by
  exact Codes192Data.mixed_shape_code204

theorem mixed_rows_code204 :
    ∀ i : Fin ((mixedCoordinates directData).gram 204).dimension,
      MixedRowSound directData (204 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code204

theorem holo_map_shape_code205 :
    directData.holoMaps[205]!.representative < 5 ∧
    directData.holoMaps[205]!.signs.size =
      directData.holoMaps[205]!.pairNumbers.size ∧
    directData.holoMaps[205]!.pairNumbers.size =
      ((holoCoordinates directData).gram 205).dimension := by
  exact Codes192Data.holo_shape_code205

theorem holo_rows_code205 :
    ∀ i : Fin ((holoCoordinates directData).gram 205).dimension,
      HoloRowSound directData (205 : Fin 256) i := by
  exact Codes192Data.holo_rows_code205

theorem mixed_map_shape_code205 :
    directData.mixedMaps[205]!.representative < 5 ∧
    directData.mixedMaps[205]!.signs.size =
      directData.mixedMaps[205]!.pairNumbers.size ∧
    directData.mixedMaps[205]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 205).dimension := by
  exact Codes192Data.mixed_shape_code205

theorem mixed_rows_code205 :
    ∀ i : Fin ((mixedCoordinates directData).gram 205).dimension,
      MixedRowSound directData (205 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code205

theorem holo_map_shape_code206 :
    directData.holoMaps[206]!.representative < 5 ∧
    directData.holoMaps[206]!.signs.size =
      directData.holoMaps[206]!.pairNumbers.size ∧
    directData.holoMaps[206]!.pairNumbers.size =
      ((holoCoordinates directData).gram 206).dimension := by
  exact Codes192Data.holo_shape_code206

theorem holo_rows_code206 :
    ∀ i : Fin ((holoCoordinates directData).gram 206).dimension,
      HoloRowSound directData (206 : Fin 256) i := by
  exact Codes192Data.holo_rows_code206

theorem mixed_map_shape_code206 :
    directData.mixedMaps[206]!.representative < 5 ∧
    directData.mixedMaps[206]!.signs.size =
      directData.mixedMaps[206]!.pairNumbers.size ∧
    directData.mixedMaps[206]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 206).dimension := by
  exact Codes192Data.mixed_shape_code206

theorem mixed_rows_code206 :
    ∀ i : Fin ((mixedCoordinates directData).gram 206).dimension,
      MixedRowSound directData (206 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code206

theorem holo_map_shape_code207 :
    directData.holoMaps[207]!.representative < 5 ∧
    directData.holoMaps[207]!.signs.size =
      directData.holoMaps[207]!.pairNumbers.size ∧
    directData.holoMaps[207]!.pairNumbers.size =
      ((holoCoordinates directData).gram 207).dimension := by
  exact Codes192Data.holo_shape_code207

theorem holo_rows_code207 :
    ∀ i : Fin ((holoCoordinates directData).gram 207).dimension,
      HoloRowSound directData (207 : Fin 256) i := by
  exact Codes192Data.holo_rows_code207

theorem mixed_map_shape_code207 :
    directData.mixedMaps[207]!.representative < 5 ∧
    directData.mixedMaps[207]!.signs.size =
      directData.mixedMaps[207]!.pairNumbers.size ∧
    directData.mixedMaps[207]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 207).dimension := by
  exact Codes192Data.mixed_shape_code207

theorem mixed_rows_code207 :
    ∀ i : Fin ((mixedCoordinates directData).gram 207).dimension,
      MixedRowSound directData (207 : Fin 256) i := by
  exact Codes192Data.mixed_rows_code207

end PauliDirectGramDraft.FiniteBlockCertificates
