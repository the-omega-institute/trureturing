import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots

open Classical Finset LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature where
  Params := ℕ
  State n := Finset (Fin n × Fin n)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ → ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ E => eulerianEval E) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law O := ¬ ∃ (n : ℕ) (E : Finset (Fin n × Fin n)) (t : ℤ),
    (∀ uv ∈ E, uv.1 ≠ uv.2) ∧ t ≠ 0 ∧ t ≠ -1 ∧ O.readout () n E t = 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h ⟨0, ∅, 1, by simp, by decide, by decide, rfl⟩

private theorem labeling_nonempty (V : Type) [Fintype V] :
    (univ : Finset (V ≃ Fin (Fintype.card V))).Nonempty :=
  ⟨Fintype.equivFin V, mem_univ _⟩

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  let opposite : Finset (Fin 2 × Fin 2) := univ.filter (fun a => a.1 ≠ a.2)
  refine ⟨2, ∅, opposite, ?_⟩
  intro h
  have equalAtTwo := congrFun h 2
  change eulerianEval (∅ : Finset (Fin 2 × Fin 2)) 2 = eulerianEval opposite 2 at equalAtTwo
  have different : eulerianEval (∅ : Finset (Fin 2 × Fin 2)) 2 < eulerianEval opposite 2 := by
    unfold eulerianEval
    apply sum_lt_sum_of_nonempty
    · exact labeling_nonempty (Fin 2)
    · intro σ _
      have hasDescent :
          0 < (opposite.filter (fun a => σ a.2 < σ a.1)).card := by
        apply card_pos.mpr
        refine ⟨(σ.symm 1, σ.symm 0), ?_⟩
        simp [opposite]
      simpa using pow_lt_pow_right₀ (show (1 : ℤ) < 2 by decide) hasDescent
  exact different.ne equalAtTwo

def realization : Registration arena (¬ claim) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j h
      exact False.elim (h (Subsingleton.elim _ _))
    · intro i
      exact nomatch i
  dependence := actual_dependence

def resultRegistration :
    LeanInformationAudit.Contract.Registration.{0,0,1,0,0,0,0,0,0,0,0,0}
      (@result) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots.resultRegistrationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots.realization
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨realization⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ E => eulerianEval E) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots
      name := `D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots.claim
      path := #["arg"] }
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms resultRegistration

end

end Reg.D5.S3.Combinatorics.Graph.Eulerian.IntegerRoots
