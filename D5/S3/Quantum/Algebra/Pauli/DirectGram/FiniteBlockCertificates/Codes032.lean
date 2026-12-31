/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code032 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes032.holo_rows_code032
   digest: Exact holo_rows_code032 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode032.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode032.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode033.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode033.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode034.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode034.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode035.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode035.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode036.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode036.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode037.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode037.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode038.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode038.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode039.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode039.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode040.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode040.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode041.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode041.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode042.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode042.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode043.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode043.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode044.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode044.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode045.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode045.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode046.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode046.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.HoloCode047.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes032Data.MixedCode047.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code032 :
    directData.holoMaps[32]!.representative < 5 ∧
    directData.holoMaps[32]!.signs.size =
      directData.holoMaps[32]!.pairNumbers.size ∧
    directData.holoMaps[32]!.pairNumbers.size =
      ((holoCoordinates directData).gram 32).dimension := by
  exact Codes032Data.holo_shape_code032

theorem holo_rows_code032 :
    ∀ i : Fin ((holoCoordinates directData).gram 32).dimension,
      HoloRowSound directData (32 : Fin 256) i := by
  exact Codes032Data.holo_rows_code032

theorem mixed_map_shape_code032 :
    directData.mixedMaps[32]!.representative < 5 ∧
    directData.mixedMaps[32]!.signs.size =
      directData.mixedMaps[32]!.pairNumbers.size ∧
    directData.mixedMaps[32]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 32).dimension := by
  exact Codes032Data.mixed_shape_code032

theorem mixed_rows_code032 :
    ∀ i : Fin ((mixedCoordinates directData).gram 32).dimension,
      MixedRowSound directData (32 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code032

theorem holo_map_shape_code033 :
    directData.holoMaps[33]!.representative < 5 ∧
    directData.holoMaps[33]!.signs.size =
      directData.holoMaps[33]!.pairNumbers.size ∧
    directData.holoMaps[33]!.pairNumbers.size =
      ((holoCoordinates directData).gram 33).dimension := by
  exact Codes032Data.holo_shape_code033

theorem holo_rows_code033 :
    ∀ i : Fin ((holoCoordinates directData).gram 33).dimension,
      HoloRowSound directData (33 : Fin 256) i := by
  exact Codes032Data.holo_rows_code033

theorem mixed_map_shape_code033 :
    directData.mixedMaps[33]!.representative < 5 ∧
    directData.mixedMaps[33]!.signs.size =
      directData.mixedMaps[33]!.pairNumbers.size ∧
    directData.mixedMaps[33]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 33).dimension := by
  exact Codes032Data.mixed_shape_code033

theorem mixed_rows_code033 :
    ∀ i : Fin ((mixedCoordinates directData).gram 33).dimension,
      MixedRowSound directData (33 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code033

theorem holo_map_shape_code034 :
    directData.holoMaps[34]!.representative < 5 ∧
    directData.holoMaps[34]!.signs.size =
      directData.holoMaps[34]!.pairNumbers.size ∧
    directData.holoMaps[34]!.pairNumbers.size =
      ((holoCoordinates directData).gram 34).dimension := by
  exact Codes032Data.holo_shape_code034

theorem holo_rows_code034 :
    ∀ i : Fin ((holoCoordinates directData).gram 34).dimension,
      HoloRowSound directData (34 : Fin 256) i := by
  exact Codes032Data.holo_rows_code034

theorem mixed_map_shape_code034 :
    directData.mixedMaps[34]!.representative < 5 ∧
    directData.mixedMaps[34]!.signs.size =
      directData.mixedMaps[34]!.pairNumbers.size ∧
    directData.mixedMaps[34]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 34).dimension := by
  exact Codes032Data.mixed_shape_code034

theorem mixed_rows_code034 :
    ∀ i : Fin ((mixedCoordinates directData).gram 34).dimension,
      MixedRowSound directData (34 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code034

theorem holo_map_shape_code035 :
    directData.holoMaps[35]!.representative < 5 ∧
    directData.holoMaps[35]!.signs.size =
      directData.holoMaps[35]!.pairNumbers.size ∧
    directData.holoMaps[35]!.pairNumbers.size =
      ((holoCoordinates directData).gram 35).dimension := by
  exact Codes032Data.holo_shape_code035

theorem holo_rows_code035 :
    ∀ i : Fin ((holoCoordinates directData).gram 35).dimension,
      HoloRowSound directData (35 : Fin 256) i := by
  exact Codes032Data.holo_rows_code035

theorem mixed_map_shape_code035 :
    directData.mixedMaps[35]!.representative < 5 ∧
    directData.mixedMaps[35]!.signs.size =
      directData.mixedMaps[35]!.pairNumbers.size ∧
    directData.mixedMaps[35]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 35).dimension := by
  exact Codes032Data.mixed_shape_code035

theorem mixed_rows_code035 :
    ∀ i : Fin ((mixedCoordinates directData).gram 35).dimension,
      MixedRowSound directData (35 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code035

theorem holo_map_shape_code036 :
    directData.holoMaps[36]!.representative < 5 ∧
    directData.holoMaps[36]!.signs.size =
      directData.holoMaps[36]!.pairNumbers.size ∧
    directData.holoMaps[36]!.pairNumbers.size =
      ((holoCoordinates directData).gram 36).dimension := by
  exact Codes032Data.holo_shape_code036

theorem holo_rows_code036 :
    ∀ i : Fin ((holoCoordinates directData).gram 36).dimension,
      HoloRowSound directData (36 : Fin 256) i := by
  exact Codes032Data.holo_rows_code036

theorem mixed_map_shape_code036 :
    directData.mixedMaps[36]!.representative < 5 ∧
    directData.mixedMaps[36]!.signs.size =
      directData.mixedMaps[36]!.pairNumbers.size ∧
    directData.mixedMaps[36]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 36).dimension := by
  exact Codes032Data.mixed_shape_code036

theorem mixed_rows_code036 :
    ∀ i : Fin ((mixedCoordinates directData).gram 36).dimension,
      MixedRowSound directData (36 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code036

theorem holo_map_shape_code037 :
    directData.holoMaps[37]!.representative < 5 ∧
    directData.holoMaps[37]!.signs.size =
      directData.holoMaps[37]!.pairNumbers.size ∧
    directData.holoMaps[37]!.pairNumbers.size =
      ((holoCoordinates directData).gram 37).dimension := by
  exact Codes032Data.holo_shape_code037

theorem holo_rows_code037 :
    ∀ i : Fin ((holoCoordinates directData).gram 37).dimension,
      HoloRowSound directData (37 : Fin 256) i := by
  exact Codes032Data.holo_rows_code037

theorem mixed_map_shape_code037 :
    directData.mixedMaps[37]!.representative < 5 ∧
    directData.mixedMaps[37]!.signs.size =
      directData.mixedMaps[37]!.pairNumbers.size ∧
    directData.mixedMaps[37]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 37).dimension := by
  exact Codes032Data.mixed_shape_code037

theorem mixed_rows_code037 :
    ∀ i : Fin ((mixedCoordinates directData).gram 37).dimension,
      MixedRowSound directData (37 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code037

theorem holo_map_shape_code038 :
    directData.holoMaps[38]!.representative < 5 ∧
    directData.holoMaps[38]!.signs.size =
      directData.holoMaps[38]!.pairNumbers.size ∧
    directData.holoMaps[38]!.pairNumbers.size =
      ((holoCoordinates directData).gram 38).dimension := by
  exact Codes032Data.holo_shape_code038

theorem holo_rows_code038 :
    ∀ i : Fin ((holoCoordinates directData).gram 38).dimension,
      HoloRowSound directData (38 : Fin 256) i := by
  exact Codes032Data.holo_rows_code038

theorem mixed_map_shape_code038 :
    directData.mixedMaps[38]!.representative < 5 ∧
    directData.mixedMaps[38]!.signs.size =
      directData.mixedMaps[38]!.pairNumbers.size ∧
    directData.mixedMaps[38]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 38).dimension := by
  exact Codes032Data.mixed_shape_code038

theorem mixed_rows_code038 :
    ∀ i : Fin ((mixedCoordinates directData).gram 38).dimension,
      MixedRowSound directData (38 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code038

theorem holo_map_shape_code039 :
    directData.holoMaps[39]!.representative < 5 ∧
    directData.holoMaps[39]!.signs.size =
      directData.holoMaps[39]!.pairNumbers.size ∧
    directData.holoMaps[39]!.pairNumbers.size =
      ((holoCoordinates directData).gram 39).dimension := by
  exact Codes032Data.holo_shape_code039

theorem holo_rows_code039 :
    ∀ i : Fin ((holoCoordinates directData).gram 39).dimension,
      HoloRowSound directData (39 : Fin 256) i := by
  exact Codes032Data.holo_rows_code039

theorem mixed_map_shape_code039 :
    directData.mixedMaps[39]!.representative < 5 ∧
    directData.mixedMaps[39]!.signs.size =
      directData.mixedMaps[39]!.pairNumbers.size ∧
    directData.mixedMaps[39]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 39).dimension := by
  exact Codes032Data.mixed_shape_code039

theorem mixed_rows_code039 :
    ∀ i : Fin ((mixedCoordinates directData).gram 39).dimension,
      MixedRowSound directData (39 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code039

theorem holo_map_shape_code040 :
    directData.holoMaps[40]!.representative < 5 ∧
    directData.holoMaps[40]!.signs.size =
      directData.holoMaps[40]!.pairNumbers.size ∧
    directData.holoMaps[40]!.pairNumbers.size =
      ((holoCoordinates directData).gram 40).dimension := by
  exact Codes032Data.holo_shape_code040

theorem holo_rows_code040 :
    ∀ i : Fin ((holoCoordinates directData).gram 40).dimension,
      HoloRowSound directData (40 : Fin 256) i := by
  exact Codes032Data.holo_rows_code040

theorem mixed_map_shape_code040 :
    directData.mixedMaps[40]!.representative < 5 ∧
    directData.mixedMaps[40]!.signs.size =
      directData.mixedMaps[40]!.pairNumbers.size ∧
    directData.mixedMaps[40]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 40).dimension := by
  exact Codes032Data.mixed_shape_code040

theorem mixed_rows_code040 :
    ∀ i : Fin ((mixedCoordinates directData).gram 40).dimension,
      MixedRowSound directData (40 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code040

theorem holo_map_shape_code041 :
    directData.holoMaps[41]!.representative < 5 ∧
    directData.holoMaps[41]!.signs.size =
      directData.holoMaps[41]!.pairNumbers.size ∧
    directData.holoMaps[41]!.pairNumbers.size =
      ((holoCoordinates directData).gram 41).dimension := by
  exact Codes032Data.holo_shape_code041

theorem holo_rows_code041 :
    ∀ i : Fin ((holoCoordinates directData).gram 41).dimension,
      HoloRowSound directData (41 : Fin 256) i := by
  exact Codes032Data.holo_rows_code041

theorem mixed_map_shape_code041 :
    directData.mixedMaps[41]!.representative < 5 ∧
    directData.mixedMaps[41]!.signs.size =
      directData.mixedMaps[41]!.pairNumbers.size ∧
    directData.mixedMaps[41]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 41).dimension := by
  exact Codes032Data.mixed_shape_code041

theorem mixed_rows_code041 :
    ∀ i : Fin ((mixedCoordinates directData).gram 41).dimension,
      MixedRowSound directData (41 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code041

theorem holo_map_shape_code042 :
    directData.holoMaps[42]!.representative < 5 ∧
    directData.holoMaps[42]!.signs.size =
      directData.holoMaps[42]!.pairNumbers.size ∧
    directData.holoMaps[42]!.pairNumbers.size =
      ((holoCoordinates directData).gram 42).dimension := by
  exact Codes032Data.holo_shape_code042

theorem holo_rows_code042 :
    ∀ i : Fin ((holoCoordinates directData).gram 42).dimension,
      HoloRowSound directData (42 : Fin 256) i := by
  exact Codes032Data.holo_rows_code042

theorem mixed_map_shape_code042 :
    directData.mixedMaps[42]!.representative < 5 ∧
    directData.mixedMaps[42]!.signs.size =
      directData.mixedMaps[42]!.pairNumbers.size ∧
    directData.mixedMaps[42]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 42).dimension := by
  exact Codes032Data.mixed_shape_code042

theorem mixed_rows_code042 :
    ∀ i : Fin ((mixedCoordinates directData).gram 42).dimension,
      MixedRowSound directData (42 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code042

theorem holo_map_shape_code043 :
    directData.holoMaps[43]!.representative < 5 ∧
    directData.holoMaps[43]!.signs.size =
      directData.holoMaps[43]!.pairNumbers.size ∧
    directData.holoMaps[43]!.pairNumbers.size =
      ((holoCoordinates directData).gram 43).dimension := by
  exact Codes032Data.holo_shape_code043

theorem holo_rows_code043 :
    ∀ i : Fin ((holoCoordinates directData).gram 43).dimension,
      HoloRowSound directData (43 : Fin 256) i := by
  exact Codes032Data.holo_rows_code043

theorem mixed_map_shape_code043 :
    directData.mixedMaps[43]!.representative < 5 ∧
    directData.mixedMaps[43]!.signs.size =
      directData.mixedMaps[43]!.pairNumbers.size ∧
    directData.mixedMaps[43]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 43).dimension := by
  exact Codes032Data.mixed_shape_code043

theorem mixed_rows_code043 :
    ∀ i : Fin ((mixedCoordinates directData).gram 43).dimension,
      MixedRowSound directData (43 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code043

theorem holo_map_shape_code044 :
    directData.holoMaps[44]!.representative < 5 ∧
    directData.holoMaps[44]!.signs.size =
      directData.holoMaps[44]!.pairNumbers.size ∧
    directData.holoMaps[44]!.pairNumbers.size =
      ((holoCoordinates directData).gram 44).dimension := by
  exact Codes032Data.holo_shape_code044

theorem holo_rows_code044 :
    ∀ i : Fin ((holoCoordinates directData).gram 44).dimension,
      HoloRowSound directData (44 : Fin 256) i := by
  exact Codes032Data.holo_rows_code044

theorem mixed_map_shape_code044 :
    directData.mixedMaps[44]!.representative < 5 ∧
    directData.mixedMaps[44]!.signs.size =
      directData.mixedMaps[44]!.pairNumbers.size ∧
    directData.mixedMaps[44]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 44).dimension := by
  exact Codes032Data.mixed_shape_code044

theorem mixed_rows_code044 :
    ∀ i : Fin ((mixedCoordinates directData).gram 44).dimension,
      MixedRowSound directData (44 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code044

theorem holo_map_shape_code045 :
    directData.holoMaps[45]!.representative < 5 ∧
    directData.holoMaps[45]!.signs.size =
      directData.holoMaps[45]!.pairNumbers.size ∧
    directData.holoMaps[45]!.pairNumbers.size =
      ((holoCoordinates directData).gram 45).dimension := by
  exact Codes032Data.holo_shape_code045

theorem holo_rows_code045 :
    ∀ i : Fin ((holoCoordinates directData).gram 45).dimension,
      HoloRowSound directData (45 : Fin 256) i := by
  exact Codes032Data.holo_rows_code045

theorem mixed_map_shape_code045 :
    directData.mixedMaps[45]!.representative < 5 ∧
    directData.mixedMaps[45]!.signs.size =
      directData.mixedMaps[45]!.pairNumbers.size ∧
    directData.mixedMaps[45]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 45).dimension := by
  exact Codes032Data.mixed_shape_code045

theorem mixed_rows_code045 :
    ∀ i : Fin ((mixedCoordinates directData).gram 45).dimension,
      MixedRowSound directData (45 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code045

theorem holo_map_shape_code046 :
    directData.holoMaps[46]!.representative < 5 ∧
    directData.holoMaps[46]!.signs.size =
      directData.holoMaps[46]!.pairNumbers.size ∧
    directData.holoMaps[46]!.pairNumbers.size =
      ((holoCoordinates directData).gram 46).dimension := by
  exact Codes032Data.holo_shape_code046

theorem holo_rows_code046 :
    ∀ i : Fin ((holoCoordinates directData).gram 46).dimension,
      HoloRowSound directData (46 : Fin 256) i := by
  exact Codes032Data.holo_rows_code046

theorem mixed_map_shape_code046 :
    directData.mixedMaps[46]!.representative < 5 ∧
    directData.mixedMaps[46]!.signs.size =
      directData.mixedMaps[46]!.pairNumbers.size ∧
    directData.mixedMaps[46]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 46).dimension := by
  exact Codes032Data.mixed_shape_code046

theorem mixed_rows_code046 :
    ∀ i : Fin ((mixedCoordinates directData).gram 46).dimension,
      MixedRowSound directData (46 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code046

theorem holo_map_shape_code047 :
    directData.holoMaps[47]!.representative < 5 ∧
    directData.holoMaps[47]!.signs.size =
      directData.holoMaps[47]!.pairNumbers.size ∧
    directData.holoMaps[47]!.pairNumbers.size =
      ((holoCoordinates directData).gram 47).dimension := by
  exact Codes032Data.holo_shape_code047

theorem holo_rows_code047 :
    ∀ i : Fin ((holoCoordinates directData).gram 47).dimension,
      HoloRowSound directData (47 : Fin 256) i := by
  exact Codes032Data.holo_rows_code047

theorem mixed_map_shape_code047 :
    directData.mixedMaps[47]!.representative < 5 ∧
    directData.mixedMaps[47]!.signs.size =
      directData.mixedMaps[47]!.pairNumbers.size ∧
    directData.mixedMaps[47]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 47).dimension := by
  exact Codes032Data.mixed_shape_code047

theorem mixed_rows_code047 :
    ∀ i : Fin ((mixedCoordinates directData).gram 47).dimension,
      MixedRowSound directData (47 : Fin 256) i := by
  exact Codes032Data.mixed_rows_code047

end PauliDirectGramDraft.FiniteBlockCertificates
