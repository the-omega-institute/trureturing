/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticLiterals
   generality: I
   mirror-B: none(waiver:Internal DirectQuarticLiterals definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.Words
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloGram0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloGram1
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloGram2
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloGram3
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloGram4
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedGram0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedGram1
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedGram2
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedGram3
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedGram4
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloMaps000To127
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloMaps128To255
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedMaps000To127
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedMaps128To255
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloLocations
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.MixedLocations
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.SortedPairs
import D5.S3.Quantum.Algebra.Pauli.DirectGram.QuarticLiteralData.HoloPairsByXor

/- Same directData API and literal values; alternative private source layout.
No Lean compilation or kernel acceptance is claimed by this source generation. -/

namespace PauliDirectGramDraft.Quartic.Generated

def directData : DirectQuarticRaw where
  words := LiteralData.words
  holoGrams := #[LiteralData.holoGram0, LiteralData.holoGram1, LiteralData.holoGram2, LiteralData.holoGram3, LiteralData.holoGram4]
  mixedGrams := #[LiteralData.mixedGram0, LiteralData.mixedGram1, LiteralData.mixedGram2, LiteralData.mixedGram3, LiteralData.mixedGram4]
  holoMaps := LiteralData.holoMaps000To127 ++ LiteralData.holoMaps128To255
  mixedMaps := LiteralData.mixedMaps000To127 ++ LiteralData.mixedMaps128To255
  holoLocations := LiteralData.holoLocations
  mixedLocations := LiteralData.mixedLocations
  sortedPairs := LiteralData.sortedPairs
  holoPairsByXor := LiteralData.holoPairsByXor

end PauliDirectGramDraft.Quartic.Generated
