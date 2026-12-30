import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectBlockAssembly

/- Closed certificate source only. No Lean elaboration or kernel acceptance is claimed. -/

noncomputable section

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

/-- Exact inverse map/location coverage; the unsorted branch is vacuous. -/
def holoCoverAt (a c : CoeffIndex) : Bool :=
  if h : a ≤ c then checkHoloCover directData ⟨(a,c),h⟩ else true

end PauliDirectGramDraft.FiniteBlockCertificates
