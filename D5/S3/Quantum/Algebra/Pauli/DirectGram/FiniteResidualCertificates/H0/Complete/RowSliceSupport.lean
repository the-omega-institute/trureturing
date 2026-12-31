/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/RowSliceSupport
   generality: I
   mirror-B: none(waiver:Internal FiniteResidualCertificates/H0/Complete/RowSliceSupport definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.QuerySupport

/-! Actual-array lookup through one bounded cached row, preserving default semantics. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

theorem array_entry_of_cached_list_row
    (xs : Array Int) (flat row : List Int) (start n : Nat) (j : Fin n) (value : Int)
    (hflat : xs.toList = flat)
    (hrow : (flat.drop start).take n = row)
    (hcell : row[j.val]? = some value) : xs[start + j.val]! = value := by
  have hquery : ((flat.drop start).take n)[j.val]? = some value :=
    (congrArg (fun ys : List Int => ys[j.val]?) hrow).trans hcell
  rw [List.getElem?_take_of_lt j.isLt, List.getElem?_drop] at hquery
  apply Quartic.Generated.FiniteRowCertificates.row_array_entry_of_list_query
  exact (congrArg (fun ys : List Int => ys[start + j.val]?) hflat).trans hquery

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
