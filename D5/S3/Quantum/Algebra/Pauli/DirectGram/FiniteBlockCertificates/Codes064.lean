/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_rows_code064 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Codes064.holo_rows_code064
   digest: Exact holo_rows_code064 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode064.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode064.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode065.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode065.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode066.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode066.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode067.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode067.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode068.Rows000To019
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode068.Rows000To039
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode069.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode069.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode070.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode070.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode071.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode071.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode072.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode072.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode073.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode073.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode074.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode074.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode075.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode075.Rows000To005
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode076.Rows000To013
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode076.Rows000To027
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode077.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode077.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode078.Rows000To008
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode078.Rows000To017
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.HoloCode079.Rows000To002
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.Codes064Data.MixedCode079.Rows000To005

/-! Source-only cached query composition; kernel acceptance is pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly CodeQueries
open Quartic.Generated.FiniteRowCertificates

theorem holo_map_shape_code064 :
    directData.holoMaps[64]!.representative < 5 ∧
    directData.holoMaps[64]!.signs.size =
      directData.holoMaps[64]!.pairNumbers.size ∧
    directData.holoMaps[64]!.pairNumbers.size =
      ((holoCoordinates directData).gram 64).dimension := by
  exact Codes064Data.holo_shape_code064

theorem holo_rows_code064 :
    ∀ i : Fin ((holoCoordinates directData).gram 64).dimension,
      HoloRowSound directData (64 : Fin 256) i := by
  exact Codes064Data.holo_rows_code064

theorem mixed_map_shape_code064 :
    directData.mixedMaps[64]!.representative < 5 ∧
    directData.mixedMaps[64]!.signs.size =
      directData.mixedMaps[64]!.pairNumbers.size ∧
    directData.mixedMaps[64]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 64).dimension := by
  exact Codes064Data.mixed_shape_code064

theorem mixed_rows_code064 :
    ∀ i : Fin ((mixedCoordinates directData).gram 64).dimension,
      MixedRowSound directData (64 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code064

theorem holo_map_shape_code065 :
    directData.holoMaps[65]!.representative < 5 ∧
    directData.holoMaps[65]!.signs.size =
      directData.holoMaps[65]!.pairNumbers.size ∧
    directData.holoMaps[65]!.pairNumbers.size =
      ((holoCoordinates directData).gram 65).dimension := by
  exact Codes064Data.holo_shape_code065

theorem holo_rows_code065 :
    ∀ i : Fin ((holoCoordinates directData).gram 65).dimension,
      HoloRowSound directData (65 : Fin 256) i := by
  exact Codes064Data.holo_rows_code065

theorem mixed_map_shape_code065 :
    directData.mixedMaps[65]!.representative < 5 ∧
    directData.mixedMaps[65]!.signs.size =
      directData.mixedMaps[65]!.pairNumbers.size ∧
    directData.mixedMaps[65]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 65).dimension := by
  exact Codes064Data.mixed_shape_code065

theorem mixed_rows_code065 :
    ∀ i : Fin ((mixedCoordinates directData).gram 65).dimension,
      MixedRowSound directData (65 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code065

theorem holo_map_shape_code066 :
    directData.holoMaps[66]!.representative < 5 ∧
    directData.holoMaps[66]!.signs.size =
      directData.holoMaps[66]!.pairNumbers.size ∧
    directData.holoMaps[66]!.pairNumbers.size =
      ((holoCoordinates directData).gram 66).dimension := by
  exact Codes064Data.holo_shape_code066

theorem holo_rows_code066 :
    ∀ i : Fin ((holoCoordinates directData).gram 66).dimension,
      HoloRowSound directData (66 : Fin 256) i := by
  exact Codes064Data.holo_rows_code066

theorem mixed_map_shape_code066 :
    directData.mixedMaps[66]!.representative < 5 ∧
    directData.mixedMaps[66]!.signs.size =
      directData.mixedMaps[66]!.pairNumbers.size ∧
    directData.mixedMaps[66]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 66).dimension := by
  exact Codes064Data.mixed_shape_code066

theorem mixed_rows_code066 :
    ∀ i : Fin ((mixedCoordinates directData).gram 66).dimension,
      MixedRowSound directData (66 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code066

theorem holo_map_shape_code067 :
    directData.holoMaps[67]!.representative < 5 ∧
    directData.holoMaps[67]!.signs.size =
      directData.holoMaps[67]!.pairNumbers.size ∧
    directData.holoMaps[67]!.pairNumbers.size =
      ((holoCoordinates directData).gram 67).dimension := by
  exact Codes064Data.holo_shape_code067

theorem holo_rows_code067 :
    ∀ i : Fin ((holoCoordinates directData).gram 67).dimension,
      HoloRowSound directData (67 : Fin 256) i := by
  exact Codes064Data.holo_rows_code067

theorem mixed_map_shape_code067 :
    directData.mixedMaps[67]!.representative < 5 ∧
    directData.mixedMaps[67]!.signs.size =
      directData.mixedMaps[67]!.pairNumbers.size ∧
    directData.mixedMaps[67]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 67).dimension := by
  exact Codes064Data.mixed_shape_code067

theorem mixed_rows_code067 :
    ∀ i : Fin ((mixedCoordinates directData).gram 67).dimension,
      MixedRowSound directData (67 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code067

theorem holo_map_shape_code068 :
    directData.holoMaps[68]!.representative < 5 ∧
    directData.holoMaps[68]!.signs.size =
      directData.holoMaps[68]!.pairNumbers.size ∧
    directData.holoMaps[68]!.pairNumbers.size =
      ((holoCoordinates directData).gram 68).dimension := by
  exact Codes064Data.holo_shape_code068

theorem holo_rows_code068 :
    ∀ i : Fin ((holoCoordinates directData).gram 68).dimension,
      HoloRowSound directData (68 : Fin 256) i := by
  exact Codes064Data.holo_rows_code068

theorem mixed_map_shape_code068 :
    directData.mixedMaps[68]!.representative < 5 ∧
    directData.mixedMaps[68]!.signs.size =
      directData.mixedMaps[68]!.pairNumbers.size ∧
    directData.mixedMaps[68]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 68).dimension := by
  exact Codes064Data.mixed_shape_code068

theorem mixed_rows_code068 :
    ∀ i : Fin ((mixedCoordinates directData).gram 68).dimension,
      MixedRowSound directData (68 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code068

theorem holo_map_shape_code069 :
    directData.holoMaps[69]!.representative < 5 ∧
    directData.holoMaps[69]!.signs.size =
      directData.holoMaps[69]!.pairNumbers.size ∧
    directData.holoMaps[69]!.pairNumbers.size =
      ((holoCoordinates directData).gram 69).dimension := by
  exact Codes064Data.holo_shape_code069

theorem holo_rows_code069 :
    ∀ i : Fin ((holoCoordinates directData).gram 69).dimension,
      HoloRowSound directData (69 : Fin 256) i := by
  exact Codes064Data.holo_rows_code069

theorem mixed_map_shape_code069 :
    directData.mixedMaps[69]!.representative < 5 ∧
    directData.mixedMaps[69]!.signs.size =
      directData.mixedMaps[69]!.pairNumbers.size ∧
    directData.mixedMaps[69]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 69).dimension := by
  exact Codes064Data.mixed_shape_code069

theorem mixed_rows_code069 :
    ∀ i : Fin ((mixedCoordinates directData).gram 69).dimension,
      MixedRowSound directData (69 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code069

theorem holo_map_shape_code070 :
    directData.holoMaps[70]!.representative < 5 ∧
    directData.holoMaps[70]!.signs.size =
      directData.holoMaps[70]!.pairNumbers.size ∧
    directData.holoMaps[70]!.pairNumbers.size =
      ((holoCoordinates directData).gram 70).dimension := by
  exact Codes064Data.holo_shape_code070

theorem holo_rows_code070 :
    ∀ i : Fin ((holoCoordinates directData).gram 70).dimension,
      HoloRowSound directData (70 : Fin 256) i := by
  exact Codes064Data.holo_rows_code070

theorem mixed_map_shape_code070 :
    directData.mixedMaps[70]!.representative < 5 ∧
    directData.mixedMaps[70]!.signs.size =
      directData.mixedMaps[70]!.pairNumbers.size ∧
    directData.mixedMaps[70]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 70).dimension := by
  exact Codes064Data.mixed_shape_code070

theorem mixed_rows_code070 :
    ∀ i : Fin ((mixedCoordinates directData).gram 70).dimension,
      MixedRowSound directData (70 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code070

theorem holo_map_shape_code071 :
    directData.holoMaps[71]!.representative < 5 ∧
    directData.holoMaps[71]!.signs.size =
      directData.holoMaps[71]!.pairNumbers.size ∧
    directData.holoMaps[71]!.pairNumbers.size =
      ((holoCoordinates directData).gram 71).dimension := by
  exact Codes064Data.holo_shape_code071

theorem holo_rows_code071 :
    ∀ i : Fin ((holoCoordinates directData).gram 71).dimension,
      HoloRowSound directData (71 : Fin 256) i := by
  exact Codes064Data.holo_rows_code071

theorem mixed_map_shape_code071 :
    directData.mixedMaps[71]!.representative < 5 ∧
    directData.mixedMaps[71]!.signs.size =
      directData.mixedMaps[71]!.pairNumbers.size ∧
    directData.mixedMaps[71]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 71).dimension := by
  exact Codes064Data.mixed_shape_code071

theorem mixed_rows_code071 :
    ∀ i : Fin ((mixedCoordinates directData).gram 71).dimension,
      MixedRowSound directData (71 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code071

theorem holo_map_shape_code072 :
    directData.holoMaps[72]!.representative < 5 ∧
    directData.holoMaps[72]!.signs.size =
      directData.holoMaps[72]!.pairNumbers.size ∧
    directData.holoMaps[72]!.pairNumbers.size =
      ((holoCoordinates directData).gram 72).dimension := by
  exact Codes064Data.holo_shape_code072

theorem holo_rows_code072 :
    ∀ i : Fin ((holoCoordinates directData).gram 72).dimension,
      HoloRowSound directData (72 : Fin 256) i := by
  exact Codes064Data.holo_rows_code072

theorem mixed_map_shape_code072 :
    directData.mixedMaps[72]!.representative < 5 ∧
    directData.mixedMaps[72]!.signs.size =
      directData.mixedMaps[72]!.pairNumbers.size ∧
    directData.mixedMaps[72]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 72).dimension := by
  exact Codes064Data.mixed_shape_code072

theorem mixed_rows_code072 :
    ∀ i : Fin ((mixedCoordinates directData).gram 72).dimension,
      MixedRowSound directData (72 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code072

theorem holo_map_shape_code073 :
    directData.holoMaps[73]!.representative < 5 ∧
    directData.holoMaps[73]!.signs.size =
      directData.holoMaps[73]!.pairNumbers.size ∧
    directData.holoMaps[73]!.pairNumbers.size =
      ((holoCoordinates directData).gram 73).dimension := by
  exact Codes064Data.holo_shape_code073

theorem holo_rows_code073 :
    ∀ i : Fin ((holoCoordinates directData).gram 73).dimension,
      HoloRowSound directData (73 : Fin 256) i := by
  exact Codes064Data.holo_rows_code073

theorem mixed_map_shape_code073 :
    directData.mixedMaps[73]!.representative < 5 ∧
    directData.mixedMaps[73]!.signs.size =
      directData.mixedMaps[73]!.pairNumbers.size ∧
    directData.mixedMaps[73]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 73).dimension := by
  exact Codes064Data.mixed_shape_code073

theorem mixed_rows_code073 :
    ∀ i : Fin ((mixedCoordinates directData).gram 73).dimension,
      MixedRowSound directData (73 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code073

theorem holo_map_shape_code074 :
    directData.holoMaps[74]!.representative < 5 ∧
    directData.holoMaps[74]!.signs.size =
      directData.holoMaps[74]!.pairNumbers.size ∧
    directData.holoMaps[74]!.pairNumbers.size =
      ((holoCoordinates directData).gram 74).dimension := by
  exact Codes064Data.holo_shape_code074

theorem holo_rows_code074 :
    ∀ i : Fin ((holoCoordinates directData).gram 74).dimension,
      HoloRowSound directData (74 : Fin 256) i := by
  exact Codes064Data.holo_rows_code074

theorem mixed_map_shape_code074 :
    directData.mixedMaps[74]!.representative < 5 ∧
    directData.mixedMaps[74]!.signs.size =
      directData.mixedMaps[74]!.pairNumbers.size ∧
    directData.mixedMaps[74]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 74).dimension := by
  exact Codes064Data.mixed_shape_code074

theorem mixed_rows_code074 :
    ∀ i : Fin ((mixedCoordinates directData).gram 74).dimension,
      MixedRowSound directData (74 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code074

theorem holo_map_shape_code075 :
    directData.holoMaps[75]!.representative < 5 ∧
    directData.holoMaps[75]!.signs.size =
      directData.holoMaps[75]!.pairNumbers.size ∧
    directData.holoMaps[75]!.pairNumbers.size =
      ((holoCoordinates directData).gram 75).dimension := by
  exact Codes064Data.holo_shape_code075

theorem holo_rows_code075 :
    ∀ i : Fin ((holoCoordinates directData).gram 75).dimension,
      HoloRowSound directData (75 : Fin 256) i := by
  exact Codes064Data.holo_rows_code075

theorem mixed_map_shape_code075 :
    directData.mixedMaps[75]!.representative < 5 ∧
    directData.mixedMaps[75]!.signs.size =
      directData.mixedMaps[75]!.pairNumbers.size ∧
    directData.mixedMaps[75]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 75).dimension := by
  exact Codes064Data.mixed_shape_code075

theorem mixed_rows_code075 :
    ∀ i : Fin ((mixedCoordinates directData).gram 75).dimension,
      MixedRowSound directData (75 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code075

theorem holo_map_shape_code076 :
    directData.holoMaps[76]!.representative < 5 ∧
    directData.holoMaps[76]!.signs.size =
      directData.holoMaps[76]!.pairNumbers.size ∧
    directData.holoMaps[76]!.pairNumbers.size =
      ((holoCoordinates directData).gram 76).dimension := by
  exact Codes064Data.holo_shape_code076

theorem holo_rows_code076 :
    ∀ i : Fin ((holoCoordinates directData).gram 76).dimension,
      HoloRowSound directData (76 : Fin 256) i := by
  exact Codes064Data.holo_rows_code076

theorem mixed_map_shape_code076 :
    directData.mixedMaps[76]!.representative < 5 ∧
    directData.mixedMaps[76]!.signs.size =
      directData.mixedMaps[76]!.pairNumbers.size ∧
    directData.mixedMaps[76]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 76).dimension := by
  exact Codes064Data.mixed_shape_code076

theorem mixed_rows_code076 :
    ∀ i : Fin ((mixedCoordinates directData).gram 76).dimension,
      MixedRowSound directData (76 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code076

theorem holo_map_shape_code077 :
    directData.holoMaps[77]!.representative < 5 ∧
    directData.holoMaps[77]!.signs.size =
      directData.holoMaps[77]!.pairNumbers.size ∧
    directData.holoMaps[77]!.pairNumbers.size =
      ((holoCoordinates directData).gram 77).dimension := by
  exact Codes064Data.holo_shape_code077

theorem holo_rows_code077 :
    ∀ i : Fin ((holoCoordinates directData).gram 77).dimension,
      HoloRowSound directData (77 : Fin 256) i := by
  exact Codes064Data.holo_rows_code077

theorem mixed_map_shape_code077 :
    directData.mixedMaps[77]!.representative < 5 ∧
    directData.mixedMaps[77]!.signs.size =
      directData.mixedMaps[77]!.pairNumbers.size ∧
    directData.mixedMaps[77]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 77).dimension := by
  exact Codes064Data.mixed_shape_code077

theorem mixed_rows_code077 :
    ∀ i : Fin ((mixedCoordinates directData).gram 77).dimension,
      MixedRowSound directData (77 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code077

theorem holo_map_shape_code078 :
    directData.holoMaps[78]!.representative < 5 ∧
    directData.holoMaps[78]!.signs.size =
      directData.holoMaps[78]!.pairNumbers.size ∧
    directData.holoMaps[78]!.pairNumbers.size =
      ((holoCoordinates directData).gram 78).dimension := by
  exact Codes064Data.holo_shape_code078

theorem holo_rows_code078 :
    ∀ i : Fin ((holoCoordinates directData).gram 78).dimension,
      HoloRowSound directData (78 : Fin 256) i := by
  exact Codes064Data.holo_rows_code078

theorem mixed_map_shape_code078 :
    directData.mixedMaps[78]!.representative < 5 ∧
    directData.mixedMaps[78]!.signs.size =
      directData.mixedMaps[78]!.pairNumbers.size ∧
    directData.mixedMaps[78]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 78).dimension := by
  exact Codes064Data.mixed_shape_code078

theorem mixed_rows_code078 :
    ∀ i : Fin ((mixedCoordinates directData).gram 78).dimension,
      MixedRowSound directData (78 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code078

theorem holo_map_shape_code079 :
    directData.holoMaps[79]!.representative < 5 ∧
    directData.holoMaps[79]!.signs.size =
      directData.holoMaps[79]!.pairNumbers.size ∧
    directData.holoMaps[79]!.pairNumbers.size =
      ((holoCoordinates directData).gram 79).dimension := by
  exact Codes064Data.holo_shape_code079

theorem holo_rows_code079 :
    ∀ i : Fin ((holoCoordinates directData).gram 79).dimension,
      HoloRowSound directData (79 : Fin 256) i := by
  exact Codes064Data.holo_rows_code079

theorem mixed_map_shape_code079 :
    directData.mixedMaps[79]!.representative < 5 ∧
    directData.mixedMaps[79]!.signs.size =
      directData.mixedMaps[79]!.pairNumbers.size ∧
    directData.mixedMaps[79]!.pairNumbers.size =
      ((mixedCoordinates directData).gram 79).dimension := by
  exact Codes064Data.mixed_shape_code079

theorem mixed_rows_code079 :
    ∀ i : Fin ((mixedCoordinates directData).gram 79).dimension,
      MixedRowSound directData (79 : Fin 256) i := by
  exact Codes064Data.mixed_rows_code079

end PauliDirectGramDraft.FiniteBlockCertificates
