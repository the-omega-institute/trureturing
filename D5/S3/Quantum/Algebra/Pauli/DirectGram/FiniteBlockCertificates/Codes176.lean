/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code176 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes176.holo_rows_code176
   digest: Exact holo_rows_code176 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode176.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode176.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode177.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode177.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode178.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode178.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode179.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode179.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode180.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode180.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode181.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode181.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode182.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode182.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode183.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode183.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode184.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode184.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode185.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode185.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode186.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode186.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode187.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode187.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode188.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode188.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode189.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode189.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode190.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode190.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.HoloCode191.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes176Data.MixedCode191.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code176 :
    directData.holoMaps[176]!.representative < 5 ∧
    directData.holoMaps[176]!.signs.size =
      directData.holoMaps[176]!.pairNumbers.size ∧
    directData.holoMaps[176]!.pairNumbers.size =
      ((holoCoordinates directData).gram 176).dimension := by
  exact Codes176Data.holo_shape_code176

theorem holo_rows_code176 :
    ∀ i : Fin ((holoCoordinates directData).gram 176).dimension,
      HoloRowSound directData (176 : Fin 256) i := by
  exact Codes176Data.holo_rows_code176

theorem mixed_map_shape_code176 :
    directData.mixedMaps[176]!.representative < 5 ∧
    directData.mixedMaps[176]!.signs.size =
      directData.mixedMaps[176]!.pairNumbers.size ∧
    directData.mixedMaps[176]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 176).dimension := by
  exact Codes176Data.mixed_shape_code176

theorem mixed_rows_code176 :
    ∀ i : Fin ((mixedCoordinates directData).gram 176).dimension,
      MixedRowSound directData (176 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code176

theorem holo_map_shape_code177 :
    directData.holoMaps[177]!.representative < 5 ∧
    directData.holoMaps[177]!.signs.size =
      directData.holoMaps[177]!.pairNumbers.size ∧
    directData.holoMaps[177]!.pairNumbers.size =
      ((holoCoordinates directData).gram 177).dimension := by
  exact Codes176Data.holo_shape_code177

theorem holo_rows_code177 :
    ∀ i : Fin ((holoCoordinates directData).gram 177).dimension,
      HoloRowSound directData (177 : Fin 256) i := by
  exact Codes176Data.holo_rows_code177

theorem mixed_map_shape_code177 :
    directData.mixedMaps[177]!.representative < 5 ∧
    directData.mixedMaps[177]!.signs.size =
      directData.mixedMaps[177]!.pairNumbers.size ∧
    directData.mixedMaps[177]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 177).dimension := by
  exact Codes176Data.mixed_shape_code177

theorem mixed_rows_code177 :
    ∀ i : Fin ((mixedCoordinates directData).gram 177).dimension,
      MixedRowSound directData (177 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code177

theorem holo_map_shape_code178 :
    directData.holoMaps[178]!.representative < 5 ∧
    directData.holoMaps[178]!.signs.size =
      directData.holoMaps[178]!.pairNumbers.size ∧
    directData.holoMaps[178]!.pairNumbers.size =
      ((holoCoordinates directData).gram 178).dimension := by
  exact Codes176Data.holo_shape_code178

theorem holo_rows_code178 :
    ∀ i : Fin ((holoCoordinates directData).gram 178).dimension,
      HoloRowSound directData (178 : Fin 256) i := by
  exact Codes176Data.holo_rows_code178

theorem mixed_map_shape_code178 :
    directData.mixedMaps[178]!.representative < 5 ∧
    directData.mixedMaps[178]!.signs.size =
      directData.mixedMaps[178]!.pairNumbers.size ∧
    directData.mixedMaps[178]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 178).dimension := by
  exact Codes176Data.mixed_shape_code178

theorem mixed_rows_code178 :
    ∀ i : Fin ((mixedCoordinates directData).gram 178).dimension,
      MixedRowSound directData (178 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code178

theorem holo_map_shape_code179 :
    directData.holoMaps[179]!.representative < 5 ∧
    directData.holoMaps[179]!.signs.size =
      directData.holoMaps[179]!.pairNumbers.size ∧
    directData.holoMaps[179]!.pairNumbers.size =
      ((holoCoordinates directData).gram 179).dimension := by
  exact Codes176Data.holo_shape_code179

theorem holo_rows_code179 :
    ∀ i : Fin ((holoCoordinates directData).gram 179).dimension,
      HoloRowSound directData (179 : Fin 256) i := by
  exact Codes176Data.holo_rows_code179

theorem mixed_map_shape_code179 :
    directData.mixedMaps[179]!.representative < 5 ∧
    directData.mixedMaps[179]!.signs.size =
      directData.mixedMaps[179]!.pairNumbers.size ∧
    directData.mixedMaps[179]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 179).dimension := by
  exact Codes176Data.mixed_shape_code179

theorem mixed_rows_code179 :
    ∀ i : Fin ((mixedCoordinates directData).gram 179).dimension,
      MixedRowSound directData (179 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code179

theorem holo_map_shape_code180 :
    directData.holoMaps[180]!.representative < 5 ∧
    directData.holoMaps[180]!.signs.size =
      directData.holoMaps[180]!.pairNumbers.size ∧
    directData.holoMaps[180]!.pairNumbers.size =
      ((holoCoordinates directData).gram 180).dimension := by
  exact Codes176Data.holo_shape_code180

theorem holo_rows_code180 :
    ∀ i : Fin ((holoCoordinates directData).gram 180).dimension,
      HoloRowSound directData (180 : Fin 256) i := by
  exact Codes176Data.holo_rows_code180

theorem mixed_map_shape_code180 :
    directData.mixedMaps[180]!.representative < 5 ∧
    directData.mixedMaps[180]!.signs.size =
      directData.mixedMaps[180]!.pairNumbers.size ∧
    directData.mixedMaps[180]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 180).dimension := by
  exact Codes176Data.mixed_shape_code180

theorem mixed_rows_code180 :
    ∀ i : Fin ((mixedCoordinates directData).gram 180).dimension,
      MixedRowSound directData (180 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code180

theorem holo_map_shape_code181 :
    directData.holoMaps[181]!.representative < 5 ∧
    directData.holoMaps[181]!.signs.size =
      directData.holoMaps[181]!.pairNumbers.size ∧
    directData.holoMaps[181]!.pairNumbers.size =
      ((holoCoordinates directData).gram 181).dimension := by
  exact Codes176Data.holo_shape_code181

theorem holo_rows_code181 :
    ∀ i : Fin ((holoCoordinates directData).gram 181).dimension,
      HoloRowSound directData (181 : Fin 256) i := by
  exact Codes176Data.holo_rows_code181

theorem mixed_map_shape_code181 :
    directData.mixedMaps[181]!.representative < 5 ∧
    directData.mixedMaps[181]!.signs.size =
      directData.mixedMaps[181]!.pairNumbers.size ∧
    directData.mixedMaps[181]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 181).dimension := by
  exact Codes176Data.mixed_shape_code181

theorem mixed_rows_code181 :
    ∀ i : Fin ((mixedCoordinates directData).gram 181).dimension,
      MixedRowSound directData (181 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code181

theorem holo_map_shape_code182 :
    directData.holoMaps[182]!.representative < 5 ∧
    directData.holoMaps[182]!.signs.size =
      directData.holoMaps[182]!.pairNumbers.size ∧
    directData.holoMaps[182]!.pairNumbers.size =
      ((holoCoordinates directData).gram 182).dimension := by
  exact Codes176Data.holo_shape_code182

theorem holo_rows_code182 :
    ∀ i : Fin ((holoCoordinates directData).gram 182).dimension,
      HoloRowSound directData (182 : Fin 256) i := by
  exact Codes176Data.holo_rows_code182

theorem mixed_map_shape_code182 :
    directData.mixedMaps[182]!.representative < 5 ∧
    directData.mixedMaps[182]!.signs.size =
      directData.mixedMaps[182]!.pairNumbers.size ∧
    directData.mixedMaps[182]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 182).dimension := by
  exact Codes176Data.mixed_shape_code182

theorem mixed_rows_code182 :
    ∀ i : Fin ((mixedCoordinates directData).gram 182).dimension,
      MixedRowSound directData (182 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code182

theorem holo_map_shape_code183 :
    directData.holoMaps[183]!.representative < 5 ∧
    directData.holoMaps[183]!.signs.size =
      directData.holoMaps[183]!.pairNumbers.size ∧
    directData.holoMaps[183]!.pairNumbers.size =
      ((holoCoordinates directData).gram 183).dimension := by
  exact Codes176Data.holo_shape_code183

theorem holo_rows_code183 :
    ∀ i : Fin ((holoCoordinates directData).gram 183).dimension,
      HoloRowSound directData (183 : Fin 256) i := by
  exact Codes176Data.holo_rows_code183

theorem mixed_map_shape_code183 :
    directData.mixedMaps[183]!.representative < 5 ∧
    directData.mixedMaps[183]!.signs.size =
      directData.mixedMaps[183]!.pairNumbers.size ∧
    directData.mixedMaps[183]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 183).dimension := by
  exact Codes176Data.mixed_shape_code183

theorem mixed_rows_code183 :
    ∀ i : Fin ((mixedCoordinates directData).gram 183).dimension,
      MixedRowSound directData (183 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code183

theorem holo_map_shape_code184 :
    directData.holoMaps[184]!.representative < 5 ∧
    directData.holoMaps[184]!.signs.size =
      directData.holoMaps[184]!.pairNumbers.size ∧
    directData.holoMaps[184]!.pairNumbers.size =
      ((holoCoordinates directData).gram 184).dimension := by
  exact Codes176Data.holo_shape_code184

theorem holo_rows_code184 :
    ∀ i : Fin ((holoCoordinates directData).gram 184).dimension,
      HoloRowSound directData (184 : Fin 256) i := by
  exact Codes176Data.holo_rows_code184

theorem mixed_map_shape_code184 :
    directData.mixedMaps[184]!.representative < 5 ∧
    directData.mixedMaps[184]!.signs.size =
      directData.mixedMaps[184]!.pairNumbers.size ∧
    directData.mixedMaps[184]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 184).dimension := by
  exact Codes176Data.mixed_shape_code184

theorem mixed_rows_code184 :
    ∀ i : Fin ((mixedCoordinates directData).gram 184).dimension,
      MixedRowSound directData (184 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code184

theorem holo_map_shape_code185 :
    directData.holoMaps[185]!.representative < 5 ∧
    directData.holoMaps[185]!.signs.size =
      directData.holoMaps[185]!.pairNumbers.size ∧
    directData.holoMaps[185]!.pairNumbers.size =
      ((holoCoordinates directData).gram 185).dimension := by
  exact Codes176Data.holo_shape_code185

theorem holo_rows_code185 :
    ∀ i : Fin ((holoCoordinates directData).gram 185).dimension,
      HoloRowSound directData (185 : Fin 256) i := by
  exact Codes176Data.holo_rows_code185

theorem mixed_map_shape_code185 :
    directData.mixedMaps[185]!.representative < 5 ∧
    directData.mixedMaps[185]!.signs.size =
      directData.mixedMaps[185]!.pairNumbers.size ∧
    directData.mixedMaps[185]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 185).dimension := by
  exact Codes176Data.mixed_shape_code185

theorem mixed_rows_code185 :
    ∀ i : Fin ((mixedCoordinates directData).gram 185).dimension,
      MixedRowSound directData (185 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code185

theorem holo_map_shape_code186 :
    directData.holoMaps[186]!.representative < 5 ∧
    directData.holoMaps[186]!.signs.size =
      directData.holoMaps[186]!.pairNumbers.size ∧
    directData.holoMaps[186]!.pairNumbers.size =
      ((holoCoordinates directData).gram 186).dimension := by
  exact Codes176Data.holo_shape_code186

theorem holo_rows_code186 :
    ∀ i : Fin ((holoCoordinates directData).gram 186).dimension,
      HoloRowSound directData (186 : Fin 256) i := by
  exact Codes176Data.holo_rows_code186

theorem mixed_map_shape_code186 :
    directData.mixedMaps[186]!.representative < 5 ∧
    directData.mixedMaps[186]!.signs.size =
      directData.mixedMaps[186]!.pairNumbers.size ∧
    directData.mixedMaps[186]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 186).dimension := by
  exact Codes176Data.mixed_shape_code186

theorem mixed_rows_code186 :
    ∀ i : Fin ((mixedCoordinates directData).gram 186).dimension,
      MixedRowSound directData (186 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code186

theorem holo_map_shape_code187 :
    directData.holoMaps[187]!.representative < 5 ∧
    directData.holoMaps[187]!.signs.size =
      directData.holoMaps[187]!.pairNumbers.size ∧
    directData.holoMaps[187]!.pairNumbers.size =
      ((holoCoordinates directData).gram 187).dimension := by
  exact Codes176Data.holo_shape_code187

theorem holo_rows_code187 :
    ∀ i : Fin ((holoCoordinates directData).gram 187).dimension,
      HoloRowSound directData (187 : Fin 256) i := by
  exact Codes176Data.holo_rows_code187

theorem mixed_map_shape_code187 :
    directData.mixedMaps[187]!.representative < 5 ∧
    directData.mixedMaps[187]!.signs.size =
      directData.mixedMaps[187]!.pairNumbers.size ∧
    directData.mixedMaps[187]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 187).dimension := by
  exact Codes176Data.mixed_shape_code187

theorem mixed_rows_code187 :
    ∀ i : Fin ((mixedCoordinates directData).gram 187).dimension,
      MixedRowSound directData (187 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code187

theorem holo_map_shape_code188 :
    directData.holoMaps[188]!.representative < 5 ∧
    directData.holoMaps[188]!.signs.size =
      directData.holoMaps[188]!.pairNumbers.size ∧
    directData.holoMaps[188]!.pairNumbers.size =
      ((holoCoordinates directData).gram 188).dimension := by
  exact Codes176Data.holo_shape_code188

theorem holo_rows_code188 :
    ∀ i : Fin ((holoCoordinates directData).gram 188).dimension,
      HoloRowSound directData (188 : Fin 256) i := by
  exact Codes176Data.holo_rows_code188

theorem mixed_map_shape_code188 :
    directData.mixedMaps[188]!.representative < 5 ∧
    directData.mixedMaps[188]!.signs.size =
      directData.mixedMaps[188]!.pairNumbers.size ∧
    directData.mixedMaps[188]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 188).dimension := by
  exact Codes176Data.mixed_shape_code188

theorem mixed_rows_code188 :
    ∀ i : Fin ((mixedCoordinates directData).gram 188).dimension,
      MixedRowSound directData (188 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code188

theorem holo_map_shape_code189 :
    directData.holoMaps[189]!.representative < 5 ∧
    directData.holoMaps[189]!.signs.size =
      directData.holoMaps[189]!.pairNumbers.size ∧
    directData.holoMaps[189]!.pairNumbers.size =
      ((holoCoordinates directData).gram 189).dimension := by
  exact Codes176Data.holo_shape_code189

theorem holo_rows_code189 :
    ∀ i : Fin ((holoCoordinates directData).gram 189).dimension,
      HoloRowSound directData (189 : Fin 256) i := by
  exact Codes176Data.holo_rows_code189

theorem mixed_map_shape_code189 :
    directData.mixedMaps[189]!.representative < 5 ∧
    directData.mixedMaps[189]!.signs.size =
      directData.mixedMaps[189]!.pairNumbers.size ∧
    directData.mixedMaps[189]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 189).dimension := by
  exact Codes176Data.mixed_shape_code189

theorem mixed_rows_code189 :
    ∀ i : Fin ((mixedCoordinates directData).gram 189).dimension,
      MixedRowSound directData (189 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code189

theorem holo_map_shape_code190 :
    directData.holoMaps[190]!.representative < 5 ∧
    directData.holoMaps[190]!.signs.size =
      directData.holoMaps[190]!.pairNumbers.size ∧
    directData.holoMaps[190]!.pairNumbers.size =
      ((holoCoordinates directData).gram 190).dimension := by
  exact Codes176Data.holo_shape_code190

theorem holo_rows_code190 :
    ∀ i : Fin ((holoCoordinates directData).gram 190).dimension,
      HoloRowSound directData (190 : Fin 256) i := by
  exact Codes176Data.holo_rows_code190

theorem mixed_map_shape_code190 :
    directData.mixedMaps[190]!.representative < 5 ∧
    directData.mixedMaps[190]!.signs.size =
      directData.mixedMaps[190]!.pairNumbers.size ∧
    directData.mixedMaps[190]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 190).dimension := by
  exact Codes176Data.mixed_shape_code190

theorem mixed_rows_code190 :
    ∀ i : Fin ((mixedCoordinates directData).gram 190).dimension,
      MixedRowSound directData (190 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code190

theorem holo_map_shape_code191 :
    directData.holoMaps[191]!.representative < 5 ∧
    directData.holoMaps[191]!.signs.size =
      directData.holoMaps[191]!.pairNumbers.size ∧
    directData.holoMaps[191]!.pairNumbers.size =
      ((holoCoordinates directData).gram 191).dimension := by
  exact Codes176Data.holo_shape_code191

theorem holo_rows_code191 :
    ∀ i : Fin ((holoCoordinates directData).gram 191).dimension,
      HoloRowSound directData (191 : Fin 256) i := by
  exact Codes176Data.holo_rows_code191

theorem mixed_map_shape_code191 :
    directData.mixedMaps[191]!.representative < 5 ∧
    directData.mixedMaps[191]!.signs.size =
      directData.mixedMaps[191]!.pairNumbers.size ∧
    directData.mixedMaps[191]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 191).dimension := by
  exact Codes176Data.mixed_shape_code191

theorem mixed_rows_code191 :
    ∀ i : Fin ((mixedCoordinates directData).gram 191).dimension,
      MixedRowSound directData (191 : Fin 256) i := by
  exact Codes176Data.mixed_rows_code191

end PauliDirectGramDraft.FiniteBlockCertificates
