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
