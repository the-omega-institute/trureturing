import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.QueryProofs

/- Original complete K3 row claims from the actual lookup cache. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.K3.dimension := ⟨by decide⟩

/- Actual row indices 16 through 17; all j are quantified. -/

theorem K3_entry_i016 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 16 j := by
  intro j
  exact K3Queries.entry 16 j

theorem K3_symmetric_i016 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 16 j = IntegerResidualGenerated.K3.rnum j 16 := by
  intro j
  exact K3Queries.symmetric 16 j

theorem K3_dominates_i016 : IntegerResidualGenerated.K3.RowDominates 16 := by
  exact K3Queries.dominates 16

theorem K3_entry_i017 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.EntryIdentity 17 j := by
  intro j
  exact K3Queries.entry 17 j

theorem K3_symmetric_i017 :
    ∀ j : Fin IntegerResidualGenerated.K3.dimension,
      IntegerResidualGenerated.K3.rnum 17 j = IntegerResidualGenerated.K3.rnum j 17 := by
  intro j
  exact K3Queries.symmetric 17 j

theorem K3_dominates_i017 : IntegerResidualGenerated.K3.RowDominates 17 := by
  exact K3Queries.dominates 17


end PauliDirectGramDraft.FiniteResidualCertificates
