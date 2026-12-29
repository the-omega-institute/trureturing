import D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary

open _root_.D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig := realize sig (fun _ _ k => k) (fun e => nomatch e)
private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence (r : Unit) :
    ∃ (p : Unit) (k l : ℕ), actual.readout r p k ≠ actual.readout r p l :=
  ⟨(), 0, 1, Nat.zero_ne_one⟩

private abbrev Position := ULift.{u} (Fin 5)
private abbrev Label := ULift.{v} (Fin 5)

private def color (x : Position.{u}) : Label.{v} := ⟨x.down⟩

private theorem model_caps : Caps color.{u,v} := by
  unfold Caps fiber
  decide


namespace Upper

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {X : Type u} {Y : Type v} {g : X → Y} [Fintype X] [DecidableEq X] [DecidableEq Y]
      (_ : Caps g) (z : X → Y) (k : ℕ),
      (2 ≤ k → AfterBudget g z (R.readout () () k)) ∧ (3 ≤ k → BeforeBudget g z k) ∧
      Recovers g z (fun j v => decide ((after g j v).card = 1)) ∧
      (∀ j v r, UniqueColor g z j v r →
        (after g j v).card = 1 ∧ 2 ≤ (after g j (z j)).card ∧ 2 ≤ (after g j r).card ∧
        v ≠ z j ∧ v ≠ r ∧ z j ≠ r ∧ ∀ x, x ≠ j → g x = v ∨ g x = z j ∨ g x = r) ∧
      (3 < (palette g).card →
        (∀ j v r, UniqueColor g z j v r →
          (fiber g (g j)).card = 1 ∧ (fiber g v).card = 1) ∧
        Recovers g z (fun _ v => decide ((fiber g v).card = 1)))

private theorem bad : ¬ arena.{u,v}.Law erased := by
  intro h
  have impossible := (h model_caps.{u,v} color 2).1 le_rfl
  change AfterBudget color.{u,v} color 0 at impossible
  obtain ⟨encode, _⟩ := impossible
  exact Fin.elim0 (encode ⟨0⟩ ⟨0⟩)

def source : Registration arena.{u,v} (type_of% @summary_budgets.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@summary_budgets.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@summary_budgets.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``summary_budgets "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Upper


namespace Small

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ {X : Type u} {Y : Type v} {g : X → Y} [Fintype X] [DecidableEq X] [DecidableEq Y]
      (_ : Fintype.card X = 5) (_ : ∀ v, (fiber g v).card ≤ 1) (z : X → Y) (k : ℕ),
      (∀ j v, answer g z j v = none) ∧
      (AfterBudget g z k ↔ 1 ≤ R.readout () () k) ∧ (BeforeBudget g z k ↔ 1 ≤ k)

private theorem bad : ¬ arena.{u,v}.Law erased := by
  intro h
  have size : Fintype.card Position.{u} = 5 := by simp
  have small : ∀ v, (fiber color.{u,v} v).card ≤ 1 := by
    unfold fiber
    decide
  have feasible := (small_budgets size small color 1).2.1.mpr le_rfl
  have impossible := (h size small color 1).2.1.mp feasible
  change 1 ≤ 0 at impossible
  exact (by decide : ¬ 1 ≤ (0 : ℕ)) impossible

def source : Registration arena.{u,v} (type_of% @small_budgets.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@small_budgets.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@small_budgets.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``small_budgets "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Small


namespace Sharp

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ m : ℕ, Fintype.card (SharpRows m) = m + 6 ∧
      ∃ g z : SharpRows m → Option Bool, Caps g ∧
        ∀ k, (AfterBudget g z k ↔ 2 ≤ R.readout () () k) ∧ (BeforeBudget g z k ↔ 3 ≤ k)

private theorem bad : ¬ arena.Law erased := by
  intro h
  obtain ⟨g, z, caps, H⟩ := (h 0).2
  have feasible := (summary_budgets caps z 2).1 le_rfl
  have impossible := (H 2).1.mp feasible
  change 2 ≤ 0 at impossible
  exact (by decide : ¬ 2 ≤ (0 : ℕ)) impossible

def source : Registration arena (type_of% @sharp_budgets) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_budgets, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_budgets) (Realization sig) Unit Unit where
  unitName := .str ``sharp_budgets "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg", "body", "arg", "body", "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharp

end

end Reg.D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
