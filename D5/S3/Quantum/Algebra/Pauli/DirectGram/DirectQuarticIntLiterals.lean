/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/DirectQuarticIntLiterals
   generality: I
   mirror-B: none(waiver:Internal DirectQuarticIntLiterals definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Uncertified literal input or its data assembly only; this module supplies no proof of a finite certificate by itself. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticInt
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo1
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo2
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo3
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Holo4
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed0
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed1
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed2
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed3
import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerQuarticData.Mixed4

namespace PauliDirectGramDraft.Quartic.Generated

def integerGrams : CommonGramNumerators where
  denominator := 23865452385123749400000000000
  holoNumerators := #[
      PauliDirectGramDraft.Quartic.IntegerQuarticData.holo0,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.holo1,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.holo2,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.holo3,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.holo4
    ]
  holoMultipliers := #[
    124480700694, 10560401958106, 14654239803,
    417815613930, 51019084784616
  ]
  mixedNumerators := #[
      PauliDirectGramDraft.Quartic.IntegerQuarticData.mixed0,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.mixed1,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.mixed2,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.mixed3,
      PauliDirectGramDraft.Quartic.IntegerQuarticData.mixed4
    ]
  mixedMultipliers := #[
    33055682478, 422476915, 18595509,
    801481161, 670044265464
  ]

end PauliDirectGramDraft.Quartic.Generated
