import D5.S3.Quantum.Algebra.Pauli.DirectGram.IntegerResidualGenerated.H1

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.H1.dimension := ⟨by decide⟩

/- Actual row indices 16 through 19; all j are quantified. -/

theorem H1_entry_i016 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.EntryIdentity 16 j := by
  decide

theorem H1_symmetric_i016 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.rnum 16 j = IntegerResidualGenerated.H1.rnum j 16 := by
  decide

theorem H1_dominates_i016 : IntegerResidualGenerated.H1.RowDominates 16 := by
  decide

theorem H1_entry_i017 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.EntryIdentity 17 j := by
  decide

theorem H1_symmetric_i017 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.rnum 17 j = IntegerResidualGenerated.H1.rnum j 17 := by
  decide

theorem H1_dominates_i017 : IntegerResidualGenerated.H1.RowDominates 17 := by
  decide

theorem H1_entry_i018 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.EntryIdentity 18 j := by
  decide

theorem H1_symmetric_i018 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.rnum 18 j = IntegerResidualGenerated.H1.rnum j 18 := by
  decide

theorem H1_dominates_i018 : IntegerResidualGenerated.H1.RowDominates 18 := by
  decide

theorem H1_entry_i019 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.EntryIdentity 19 j := by
  decide

theorem H1_symmetric_i019 :
    ∀ j : Fin IntegerResidualGenerated.H1.dimension,
      IntegerResidualGenerated.H1.rnum 19 j = IntegerResidualGenerated.H1.rnum j 19 := by
  decide

theorem H1_dominates_i019 : IntegerResidualGenerated.H1.RowDominates 19 := by
  decide


end PauliDirectGramDraft.FiniteResidualCertificates
