import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H4

open scoped BigOperators

namespace PauliDirectGramDraft.IntegerResidualGenerated

theorem H4_scales : H4.ScaleValid := by decide
theorem H4_integer_entries : ∀ i j, H4.EntryIdentity i j := by decide
theorem H4_integer_symmetric : H4.Symmetric := by decide
theorem H4_integer_rows : ∀ i, H4.RowDominates i := by decide

theorem H4_complex_bound (v : Fin 3 → ℂ) :
    (1/200 : ℝ)*(∑ i, Complex.normSq (v i)) ≤ complexQuadratic H4.gram v := by
  exact H4.complexQuadratic_lower_bound H4_scales H4_integer_entries
    H4_integer_symmetric H4_integer_rows v

end PauliDirectGramDraft.IntegerResidualGenerated
