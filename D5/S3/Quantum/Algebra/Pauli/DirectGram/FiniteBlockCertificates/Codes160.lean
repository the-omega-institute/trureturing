/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code160 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes160.holo_rows_code160
   digest: Exact holo_rows_code160 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode160.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode160.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode161.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode161.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode162.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode162.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode163.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode163.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode164.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode164.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode165.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode165.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode166.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode166.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode167.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode167.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode168.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode168.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode169.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode169.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode170.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode170.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode171.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode171.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode172.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode172.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode173.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode173.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode174.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode174.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.HoloCode175.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes160Data.MixedCode175.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code160 :
    directData.holoMaps[160]!.representative < 5 ∧
    directData.holoMaps[160]!.signs.size =
      directData.holoMaps[160]!.pairNumbers.size ∧
    directData.holoMaps[160]!.pairNumbers.size =
      ((holoCoordinates directData).gram 160).dimension := by
  exact Codes160Data.holo_shape_code160

theorem holo_rows_code160 :
    ∀ i : Fin ((holoCoordinates directData).gram 160).dimension,
      HoloRowSound directData (160 : Fin 256) i := by
  exact Codes160Data.holo_rows_code160

theorem mixed_map_shape_code160 :
    directData.mixedMaps[160]!.representative < 5 ∧
    directData.mixedMaps[160]!.signs.size =
      directData.mixedMaps[160]!.pairNumbers.size ∧
    directData.mixedMaps[160]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 160).dimension := by
  exact Codes160Data.mixed_shape_code160

theorem mixed_rows_code160 :
    ∀ i : Fin ((mixedCoordinates directData).gram 160).dimension,
      MixedRowSound directData (160 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code160

theorem holo_map_shape_code161 :
    directData.holoMaps[161]!.representative < 5 ∧
    directData.holoMaps[161]!.signs.size =
      directData.holoMaps[161]!.pairNumbers.size ∧
    directData.holoMaps[161]!.pairNumbers.size =
      ((holoCoordinates directData).gram 161).dimension := by
  exact Codes160Data.holo_shape_code161

theorem holo_rows_code161 :
    ∀ i : Fin ((holoCoordinates directData).gram 161).dimension,
      HoloRowSound directData (161 : Fin 256) i := by
  exact Codes160Data.holo_rows_code161

theorem mixed_map_shape_code161 :
    directData.mixedMaps[161]!.representative < 5 ∧
    directData.mixedMaps[161]!.signs.size =
      directData.mixedMaps[161]!.pairNumbers.size ∧
    directData.mixedMaps[161]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 161).dimension := by
  exact Codes160Data.mixed_shape_code161

theorem mixed_rows_code161 :
    ∀ i : Fin ((mixedCoordinates directData).gram 161).dimension,
      MixedRowSound directData (161 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code161

theorem holo_map_shape_code162 :
    directData.holoMaps[162]!.representative < 5 ∧
    directData.holoMaps[162]!.signs.size =
      directData.holoMaps[162]!.pairNumbers.size ∧
    directData.holoMaps[162]!.pairNumbers.size =
      ((holoCoordinates directData).gram 162).dimension := by
  exact Codes160Data.holo_shape_code162

theorem holo_rows_code162 :
    ∀ i : Fin ((holoCoordinates directData).gram 162).dimension,
      HoloRowSound directData (162 : Fin 256) i := by
  exact Codes160Data.holo_rows_code162

theorem mixed_map_shape_code162 :
    directData.mixedMaps[162]!.representative < 5 ∧
    directData.mixedMaps[162]!.signs.size =
      directData.mixedMaps[162]!.pairNumbers.size ∧
    directData.mixedMaps[162]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 162).dimension := by
  exact Codes160Data.mixed_shape_code162

theorem mixed_rows_code162 :
    ∀ i : Fin ((mixedCoordinates directData).gram 162).dimension,
      MixedRowSound directData (162 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code162

theorem holo_map_shape_code163 :
    directData.holoMaps[163]!.representative < 5 ∧
    directData.holoMaps[163]!.signs.size =
      directData.holoMaps[163]!.pairNumbers.size ∧
    directData.holoMaps[163]!.pairNumbers.size =
      ((holoCoordinates directData).gram 163).dimension := by
  exact Codes160Data.holo_shape_code163

theorem holo_rows_code163 :
    ∀ i : Fin ((holoCoordinates directData).gram 163).dimension,
      HoloRowSound directData (163 : Fin 256) i := by
  exact Codes160Data.holo_rows_code163

theorem mixed_map_shape_code163 :
    directData.mixedMaps[163]!.representative < 5 ∧
    directData.mixedMaps[163]!.signs.size =
      directData.mixedMaps[163]!.pairNumbers.size ∧
    directData.mixedMaps[163]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 163).dimension := by
  exact Codes160Data.mixed_shape_code163

theorem mixed_rows_code163 :
    ∀ i : Fin ((mixedCoordinates directData).gram 163).dimension,
      MixedRowSound directData (163 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code163

theorem holo_map_shape_code164 :
    directData.holoMaps[164]!.representative < 5 ∧
    directData.holoMaps[164]!.signs.size =
      directData.holoMaps[164]!.pairNumbers.size ∧
    directData.holoMaps[164]!.pairNumbers.size =
      ((holoCoordinates directData).gram 164).dimension := by
  exact Codes160Data.holo_shape_code164

theorem holo_rows_code164 :
    ∀ i : Fin ((holoCoordinates directData).gram 164).dimension,
      HoloRowSound directData (164 : Fin 256) i := by
  exact Codes160Data.holo_rows_code164

theorem mixed_map_shape_code164 :
    directData.mixedMaps[164]!.representative < 5 ∧
    directData.mixedMaps[164]!.signs.size =
      directData.mixedMaps[164]!.pairNumbers.size ∧
    directData.mixedMaps[164]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 164).dimension := by
  exact Codes160Data.mixed_shape_code164

theorem mixed_rows_code164 :
    ∀ i : Fin ((mixedCoordinates directData).gram 164).dimension,
      MixedRowSound directData (164 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code164

theorem holo_map_shape_code165 :
    directData.holoMaps[165]!.representative < 5 ∧
    directData.holoMaps[165]!.signs.size =
      directData.holoMaps[165]!.pairNumbers.size ∧
    directData.holoMaps[165]!.pairNumbers.size =
      ((holoCoordinates directData).gram 165).dimension := by
  exact Codes160Data.holo_shape_code165

theorem holo_rows_code165 :
    ∀ i : Fin ((holoCoordinates directData).gram 165).dimension,
      HoloRowSound directData (165 : Fin 256) i := by
  exact Codes160Data.holo_rows_code165

theorem mixed_map_shape_code165 :
    directData.mixedMaps[165]!.representative < 5 ∧
    directData.mixedMaps[165]!.signs.size =
      directData.mixedMaps[165]!.pairNumbers.size ∧
    directData.mixedMaps[165]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 165).dimension := by
  exact Codes160Data.mixed_shape_code165

theorem mixed_rows_code165 :
    ∀ i : Fin ((mixedCoordinates directData).gram 165).dimension,
      MixedRowSound directData (165 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code165

theorem holo_map_shape_code166 :
    directData.holoMaps[166]!.representative < 5 ∧
    directData.holoMaps[166]!.signs.size =
      directData.holoMaps[166]!.pairNumbers.size ∧
    directData.holoMaps[166]!.pairNumbers.size =
      ((holoCoordinates directData).gram 166).dimension := by
  exact Codes160Data.holo_shape_code166

theorem holo_rows_code166 :
    ∀ i : Fin ((holoCoordinates directData).gram 166).dimension,
      HoloRowSound directData (166 : Fin 256) i := by
  exact Codes160Data.holo_rows_code166

theorem mixed_map_shape_code166 :
    directData.mixedMaps[166]!.representative < 5 ∧
    directData.mixedMaps[166]!.signs.size =
      directData.mixedMaps[166]!.pairNumbers.size ∧
    directData.mixedMaps[166]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 166).dimension := by
  exact Codes160Data.mixed_shape_code166

theorem mixed_rows_code166 :
    ∀ i : Fin ((mixedCoordinates directData).gram 166).dimension,
      MixedRowSound directData (166 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code166

theorem holo_map_shape_code167 :
    directData.holoMaps[167]!.representative < 5 ∧
    directData.holoMaps[167]!.signs.size =
      directData.holoMaps[167]!.pairNumbers.size ∧
    directData.holoMaps[167]!.pairNumbers.size =
      ((holoCoordinates directData).gram 167).dimension := by
  exact Codes160Data.holo_shape_code167

theorem holo_rows_code167 :
    ∀ i : Fin ((holoCoordinates directData).gram 167).dimension,
      HoloRowSound directData (167 : Fin 256) i := by
  exact Codes160Data.holo_rows_code167

theorem mixed_map_shape_code167 :
    directData.mixedMaps[167]!.representative < 5 ∧
    directData.mixedMaps[167]!.signs.size =
      directData.mixedMaps[167]!.pairNumbers.size ∧
    directData.mixedMaps[167]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 167).dimension := by
  exact Codes160Data.mixed_shape_code167

theorem mixed_rows_code167 :
    ∀ i : Fin ((mixedCoordinates directData).gram 167).dimension,
      MixedRowSound directData (167 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code167

theorem holo_map_shape_code168 :
    directData.holoMaps[168]!.representative < 5 ∧
    directData.holoMaps[168]!.signs.size =
      directData.holoMaps[168]!.pairNumbers.size ∧
    directData.holoMaps[168]!.pairNumbers.size =
      ((holoCoordinates directData).gram 168).dimension := by
  exact Codes160Data.holo_shape_code168

theorem holo_rows_code168 :
    ∀ i : Fin ((holoCoordinates directData).gram 168).dimension,
      HoloRowSound directData (168 : Fin 256) i := by
  exact Codes160Data.holo_rows_code168

theorem mixed_map_shape_code168 :
    directData.mixedMaps[168]!.representative < 5 ∧
    directData.mixedMaps[168]!.signs.size =
      directData.mixedMaps[168]!.pairNumbers.size ∧
    directData.mixedMaps[168]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 168).dimension := by
  exact Codes160Data.mixed_shape_code168

theorem mixed_rows_code168 :
    ∀ i : Fin ((mixedCoordinates directData).gram 168).dimension,
      MixedRowSound directData (168 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code168

theorem holo_map_shape_code169 :
    directData.holoMaps[169]!.representative < 5 ∧
    directData.holoMaps[169]!.signs.size =
      directData.holoMaps[169]!.pairNumbers.size ∧
    directData.holoMaps[169]!.pairNumbers.size =
      ((holoCoordinates directData).gram 169).dimension := by
  exact Codes160Data.holo_shape_code169

theorem holo_rows_code169 :
    ∀ i : Fin ((holoCoordinates directData).gram 169).dimension,
      HoloRowSound directData (169 : Fin 256) i := by
  exact Codes160Data.holo_rows_code169

theorem mixed_map_shape_code169 :
    directData.mixedMaps[169]!.representative < 5 ∧
    directData.mixedMaps[169]!.signs.size =
      directData.mixedMaps[169]!.pairNumbers.size ∧
    directData.mixedMaps[169]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 169).dimension := by
  exact Codes160Data.mixed_shape_code169

theorem mixed_rows_code169 :
    ∀ i : Fin ((mixedCoordinates directData).gram 169).dimension,
      MixedRowSound directData (169 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code169

theorem holo_map_shape_code170 :
    directData.holoMaps[170]!.representative < 5 ∧
    directData.holoMaps[170]!.signs.size =
      directData.holoMaps[170]!.pairNumbers.size ∧
    directData.holoMaps[170]!.pairNumbers.size =
      ((holoCoordinates directData).gram 170).dimension := by
  exact Codes160Data.holo_shape_code170

theorem holo_rows_code170 :
    ∀ i : Fin ((holoCoordinates directData).gram 170).dimension,
      HoloRowSound directData (170 : Fin 256) i := by
  exact Codes160Data.holo_rows_code170

theorem mixed_map_shape_code170 :
    directData.mixedMaps[170]!.representative < 5 ∧
    directData.mixedMaps[170]!.signs.size =
      directData.mixedMaps[170]!.pairNumbers.size ∧
    directData.mixedMaps[170]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 170).dimension := by
  exact Codes160Data.mixed_shape_code170

theorem mixed_rows_code170 :
    ∀ i : Fin ((mixedCoordinates directData).gram 170).dimension,
      MixedRowSound directData (170 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code170

theorem holo_map_shape_code171 :
    directData.holoMaps[171]!.representative < 5 ∧
    directData.holoMaps[171]!.signs.size =
      directData.holoMaps[171]!.pairNumbers.size ∧
    directData.holoMaps[171]!.pairNumbers.size =
      ((holoCoordinates directData).gram 171).dimension := by
  exact Codes160Data.holo_shape_code171

theorem holo_rows_code171 :
    ∀ i : Fin ((holoCoordinates directData).gram 171).dimension,
      HoloRowSound directData (171 : Fin 256) i := by
  exact Codes160Data.holo_rows_code171

theorem mixed_map_shape_code171 :
    directData.mixedMaps[171]!.representative < 5 ∧
    directData.mixedMaps[171]!.signs.size =
      directData.mixedMaps[171]!.pairNumbers.size ∧
    directData.mixedMaps[171]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 171).dimension := by
  exact Codes160Data.mixed_shape_code171

theorem mixed_rows_code171 :
    ∀ i : Fin ((mixedCoordinates directData).gram 171).dimension,
      MixedRowSound directData (171 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code171

theorem holo_map_shape_code172 :
    directData.holoMaps[172]!.representative < 5 ∧
    directData.holoMaps[172]!.signs.size =
      directData.holoMaps[172]!.pairNumbers.size ∧
    directData.holoMaps[172]!.pairNumbers.size =
      ((holoCoordinates directData).gram 172).dimension := by
  exact Codes160Data.holo_shape_code172

theorem holo_rows_code172 :
    ∀ i : Fin ((holoCoordinates directData).gram 172).dimension,
      HoloRowSound directData (172 : Fin 256) i := by
  exact Codes160Data.holo_rows_code172

theorem mixed_map_shape_code172 :
    directData.mixedMaps[172]!.representative < 5 ∧
    directData.mixedMaps[172]!.signs.size =
      directData.mixedMaps[172]!.pairNumbers.size ∧
    directData.mixedMaps[172]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 172).dimension := by
  exact Codes160Data.mixed_shape_code172

theorem mixed_rows_code172 :
    ∀ i : Fin ((mixedCoordinates directData).gram 172).dimension,
      MixedRowSound directData (172 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code172

theorem holo_map_shape_code173 :
    directData.holoMaps[173]!.representative < 5 ∧
    directData.holoMaps[173]!.signs.size =
      directData.holoMaps[173]!.pairNumbers.size ∧
    directData.holoMaps[173]!.pairNumbers.size =
      ((holoCoordinates directData).gram 173).dimension := by
  exact Codes160Data.holo_shape_code173

theorem holo_rows_code173 :
    ∀ i : Fin ((holoCoordinates directData).gram 173).dimension,
      HoloRowSound directData (173 : Fin 256) i := by
  exact Codes160Data.holo_rows_code173

theorem mixed_map_shape_code173 :
    directData.mixedMaps[173]!.representative < 5 ∧
    directData.mixedMaps[173]!.signs.size =
      directData.mixedMaps[173]!.pairNumbers.size ∧
    directData.mixedMaps[173]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 173).dimension := by
  exact Codes160Data.mixed_shape_code173

theorem mixed_rows_code173 :
    ∀ i : Fin ((mixedCoordinates directData).gram 173).dimension,
      MixedRowSound directData (173 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code173

theorem holo_map_shape_code174 :
    directData.holoMaps[174]!.representative < 5 ∧
    directData.holoMaps[174]!.signs.size =
      directData.holoMaps[174]!.pairNumbers.size ∧
    directData.holoMaps[174]!.pairNumbers.size =
      ((holoCoordinates directData).gram 174).dimension := by
  exact Codes160Data.holo_shape_code174

theorem holo_rows_code174 :
    ∀ i : Fin ((holoCoordinates directData).gram 174).dimension,
      HoloRowSound directData (174 : Fin 256) i := by
  exact Codes160Data.holo_rows_code174

theorem mixed_map_shape_code174 :
    directData.mixedMaps[174]!.representative < 5 ∧
    directData.mixedMaps[174]!.signs.size =
      directData.mixedMaps[174]!.pairNumbers.size ∧
    directData.mixedMaps[174]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 174).dimension := by
  exact Codes160Data.mixed_shape_code174

theorem mixed_rows_code174 :
    ∀ i : Fin ((mixedCoordinates directData).gram 174).dimension,
      MixedRowSound directData (174 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code174

theorem holo_map_shape_code175 :
    directData.holoMaps[175]!.representative < 5 ∧
    directData.holoMaps[175]!.signs.size =
      directData.holoMaps[175]!.pairNumbers.size ∧
    directData.holoMaps[175]!.pairNumbers.size =
      ((holoCoordinates directData).gram 175).dimension := by
  exact Codes160Data.holo_shape_code175

theorem holo_rows_code175 :
    ∀ i : Fin ((holoCoordinates directData).gram 175).dimension,
      HoloRowSound directData (175 : Fin 256) i := by
  exact Codes160Data.holo_rows_code175

theorem mixed_map_shape_code175 :
    directData.mixedMaps[175]!.representative < 5 ∧
    directData.mixedMaps[175]!.signs.size =
      directData.mixedMaps[175]!.pairNumbers.size ∧
    directData.mixedMaps[175]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 175).dimension := by
  exact Codes160Data.mixed_shape_code175

theorem mixed_rows_code175 :
    ∀ i : Fin ((mixedCoordinates directData).gram 175).dimension,
      MixedRowSound directData (175 : Fin 256) i := by
  exact Codes160Data.mixed_rows_code175

end PauliDirectGramDraft.FiniteBlockCertificates
