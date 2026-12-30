import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.K3

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

/- Actual row indices 16 through 17; all j are quantified. -/

theorem K3_entry_i016 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 16 j := by
  decide

theorem K3_symmetric_i016 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 16 j = IntegerResidualGenerated.K3.rnum j 16 := by
  decide

theorem K3_dominates_i016 : IntegerResidualGenerated.K3.RowDominates 16 := by
  decide

theorem K3_entry_i017 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 17 j := by
  decide

theorem K3_symmetric_i017 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 17 j = IntegerResidualGenerated.K3.rnum j 17 := by
  decide

theorem K3_dominates_i017 : IntegerResidualGenerated.K3.RowDominates 17 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
