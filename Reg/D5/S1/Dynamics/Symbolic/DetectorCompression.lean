import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S1.Dynamics.Symbolic.DetectorCompression
import D5.S1.Dynamics.Symbolic.MonoidCADichotomyRefutation

/-! Vary the number of retained hits for each probe. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S1.Dynamics.Symbolic.DetectorCompression

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Dynamics.Symbolic.DetectorCompression
attribute [local instance] _root_.D5.S1.Dynamics.Symbolic.MonoidCADichotomyRefutation.orMonoid

abbrev Inputs := Σ M : Type, Σ _ : Monoid M, DecidableEq M

abbrev signature : Signature where
  Params := Inputs
  State P := P.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ P := List P.1 → ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ P => @hits P.1 P.2.1 P.2.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (M : Type) [m : Monoid M] [Fintype M] [d : DecidableEq M],
    let count : M → List M → ℕ := R.readout () ⟨M, m, d⟩
    (∃ N : ℕ, ∀ x : M, x ^ N = x ^ (N + 1)) ↔
    ∀ keep dropped : List M, keep.Pairwise Commute →
      (∀ v : M, ∀ x ∈ dropped, v * x ≠ v → Fintype.card M - 1 ≤ count v keep) →
      (keep ++ dropped).prod = keep.prod

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have ha : ∃ N : ℕ, ∀ x : Bool, x ^ N = x ^ (N + 1) := ⟨1, by decide⟩
  have he := (h Bool).mp ha [] [true] (by simp) (by
    intro v x _ _
    exact (by decide : Fintype.card Bool - 1 ≤ 1))
  exact (by decide : ([true] : List Bool).prod ≠ ([] : List Bool).prod) he

def evidence : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let P : Inputs := ⟨Bool, inferInstance, inferInstance⟩
    refine ⟨P, false, true, fun h => ?_⟩
    exact (by decide : hits false [true] ≠ hits true [true]) (congrFun h [true])

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S1.Dynamics.Symbolic.DetectorCompression.result.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Symbolic.DetectorCompression.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ P => @hits P.1 P.2.1 P.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Symbolic.DetectorCompression
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S1.Dynamics.Symbolic.DetectorCompression
