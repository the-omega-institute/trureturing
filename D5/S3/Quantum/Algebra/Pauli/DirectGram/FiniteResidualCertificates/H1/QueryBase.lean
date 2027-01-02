/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/QueryBase
   generality: I
   mirror-B: none(waiver:Internal FiniteResidualCertificates/H1/QueryBase definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H1

/- Generic actual-array query bridge consumed by all three H1 query caches. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.H1Queries

abbrev Index := Fin 20

theorem array_query {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs.toList[i]? = some v) :
    xs[i]! = v := by
  have h' : xs[i]? = some v := by
    simpa only [Array.getElem?_toList] using h
  rw [getElem!_def, h']

end PauliDirectGramDraft.FiniteResidualCertificates.H1Queries
