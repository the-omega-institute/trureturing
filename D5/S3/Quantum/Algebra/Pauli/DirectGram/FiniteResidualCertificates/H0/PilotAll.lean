import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Metadata

/-! H0 source-only pilot using unchanged actual Gram, factor and residual arrays. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem H0_pilot_full_dots :
    IntegerResidualGenerated.H0.EntryIdentity 65 66 ∧
      IntegerResidualGenerated.H0.EntryIdentity 66 66 ∧
      IntegerResidualGenerated.H0.EntryIdentity 66 65 ∧
      IntegerResidualGenerated.H0.RowDominates 66 := by
  exact ⟨H0Queries.entry_65_66, H0Queries.entry_66_66,
    H0Queries.entry_66_65, H0Queries.dominates_row66⟩

end PauliDirectGramDraft.FiniteResidualCertificates
