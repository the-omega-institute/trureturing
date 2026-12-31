import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Upper.Rows24.Row31Part00

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem H0_complete_template_entry31 :
    IntegerResidualGenerated.H0.EntryIdentity 31 31 := by
  exact full_entry_31_31

theorem H0_complete_template_dominates31 :
    IntegerResidualGenerated.H0.RowDominates 31 := by
  apply full_row_dominates_of_query IntegerResidualGenerated.H0 (by rfl) 31
    fullResidualRow31 full_residual_row31_query
  decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
