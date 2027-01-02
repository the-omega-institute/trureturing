/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Common
   generality: I
   mirror-B: none(waiver:Internal FiniteBlockCertificates/Common definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Closed certificate source only. No Lean elaboration or kernel acceptance is claimed. -/

noncomputable section

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

/-- Exact inverse map/location coverage; the unsorted branch is vacuous. -/
def holoCoverAt (a c : CoeffIndex) : Bool :=
  if h : a ≤ c then checkHoloCover directData ⟨(a,c),h⟩ else true

end PauliDirectGramDraft.FiniteBlockCertificates
