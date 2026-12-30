import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H4

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.H4.dimension := ⟨by decide⟩

/- Actual row indices 0 through 2; all j are quantified. -/

theorem H4_entry_i000 :
    ∀ j : Fin IntegerResidualGenerated.H4.dimension,
      IntegerResidualGenerated.H4.EntryIdentity 0 j := by
  decide

theorem H4_symmetric_i000 :
    ∀ j : Fin IntegerResidualGenerated.H4.dimension,
      IntegerResidualGenerated.H4.rnum 0 j = IntegerResidualGenerated.H4.rnum j 0 := by
  decide

theorem H4_dominates_i000 : IntegerResidualGenerated.H4.RowDominates 0 := by
  decide

theorem H4_entry_i001 :
    ∀ j : Fin IntegerResidualGenerated.H4.dimension,
      IntegerResidualGenerated.H4.EntryIdentity 1 j := by
  decide

theorem H4_symmetric_i001 :
    ∀ j : Fin IntegerResidualGenerated.H4.dimension,
      IntegerResidualGenerated.H4.rnum 1 j = IntegerResidualGenerated.H4.rnum j 1 := by
  decide

theorem H4_dominates_i001 : IntegerResidualGenerated.H4.RowDominates 1 := by
  decide

theorem H4_entry_i002 :
    ∀ j : Fin IntegerResidualGenerated.H4.dimension,
      IntegerResidualGenerated.H4.EntryIdentity 2 j := by
  decide

theorem H4_symmetric_i002 :
    ∀ j : Fin IntegerResidualGenerated.H4.dimension,
      IntegerResidualGenerated.H4.rnum 2 j = IntegerResidualGenerated.H4.rnum j 2 := by
  decide

theorem H4_dominates_i002 : IntegerResidualGenerated.H4.RowDominates 2 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
