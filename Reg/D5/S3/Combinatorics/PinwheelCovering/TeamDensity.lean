import D5.S3.Combinatorics.PinwheelCovering.TeamDensity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! Audit instance schedulability by varying periods. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity

open _root_.D5.S3.Combinatorics.PinwheelCovering
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace ScheduleReadout

universe u s t

abbrev signature {P : Type t} (X : P → Type s) : Signature.{t, s, 0, 0, 0} where
  Params := P
  State := X
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def readout {α : Type u} (p : α → ℕ) : Bool :=
  @decide (Schedulable p) (Classical.propDecidable _)

noncomputable def actual {P : Type t} (X : P → Type s) {α : P → Type u}
    (periods : ∀ p, X p → α p → ℕ) : Realization (signature X) :=
  realize (signature X) (fun _ p x => readout (periods p x)) (fun e => nomatch e)

def rejected {P : Type t} (X : P → Type s) : Realization (signature X) :=
  realize (signature X) (fun _ _ _ => false) (fun e => nomatch e)

theorem readout_true {α : Type u} {p : α → ℕ} (hp : Schedulable p) :
    readout p = true := by
  simp [readout, hp]

theorem distinguish {α : Type u} {p q : α → ℕ} (hp : Schedulable p) (hq : ¬ Schedulable q) :
    readout p ≠ readout q := by
  simp [readout, hp, hq]

theorem constant_one {α : Type u} (i : α) : Schedulable (fun _ : α => 1) := by
  refine ⟨fun _ => i, ?_⟩
  intro s t hst _
  change (1 : ℤ) ≤ t - s
  omega

theorem constant_large {α : Type u} [Fintype α] {n : ℕ} (hn : Fintype.card α < n) :
    ¬ Schedulable (fun _ : α => n) := by
  rintro ⟨f, hf⟩
  have hi : Function.Injective (fun i : Fin n => f (i.val : ℤ)) := by
    intro i j hij
    apply Fin.ext
    have hg (i j : Fin n) (hij : f (i.val : ℤ) = f (j.val : ℤ)) : i.val ≤ j.val := by
      by_contra! hlt
      have h := hf (show (j.val : ℤ) < i.val by exact_mod_cast hlt) hij.symm
      change (n : ℤ) ≤ (i.val : ℤ) - (j.val : ℤ) at h
      omega
    exact le_antisymm (hg i j hij) (hg j i hij.symm)
  have h := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_fin] at h
  omega

theorem sensitivity {P : Type t} {X : P → Type s}
    (law : Realization (signature X) → Prop)
    (actual bad : Realization (signature X)) (hbad : ¬ law bad) :
    Sensitivity ⟨signature X, law⟩ actual := by
  constructor
  · intro i
    exact ⟨bad, fun j h => (h (Subsingleton.elim j i)).elim, (funext fun e => nomatch e), hbad⟩
  · intro e
    exact nomatch e

end ScheduleReadout

namespace oneTeam

abbrev signature := ScheduleReadout.signature (fun x : ℕ => Fin x → ℕ)
noncomputable def actual : Realization signature :=
  ScheduleReadout.actual (fun x : ℕ => Fin x → ℕ) (fun _ periods => periods)
def rejected : Realization signature := ScheduleReadout.rejected _

def arena : Arena where
  signature := signature
  Law R := ∀ {x a : ℕ}, 0 < x → a ≤ x → R.readout () x (fun _ => a) = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.noConfusion (h (x := 1) (a := 1) (by decide) (by decide))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, fun _ => 1, fun _ => 2, ?_⟩
  exact ScheduleReadout.distinguish (ScheduleReadout.constant_one (0 : Fin 1))
    (ScheduleReadout.constant_large (by decide : Fintype.card (Fin 1) < 2))

noncomputable def family : Registration arena (type_of% @cover_team) where
  actual := actual
  bridge := by
    simp [arena, actual, ScheduleReadout.actual, realize, ScheduleReadout.readout]
  variation := ⟨fun hx ha => ScheduleReadout.readout_true (cover_team hx ha),
    rejected, rejected_law⟩
  sensitivity := ScheduleReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cover_team) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.cover_team.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity.oneTeam.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.TeamDensity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end oneTeam

namespace threshold

universe u

abbrev signature : Signature.{u + 1, u, 0, 0, 0} :=
  ScheduleReadout.signature (fun α : Type u => α → ℕ)

noncomputable def actual : Realization signature.{u} :=
  ScheduleReadout.actual (fun α : Type u => α → ℕ) (fun _ periods => periods)

def rejected : Realization signature.{u} := ScheduleReadout.rejected _

def arena : Arena.{u + 1, u, 0, 0, 0} where
  signature := signature
  Law R := ∀ {α : Type u} [inst : Fintype α] (p : α → ℕ),
    (∀ i, 0 < p i) → (Finset.univ.image p).card ≤ 2 → (1 : ℚ) ≤ density p →
    R.readout () α p = true

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hcard : (Finset.univ.image (fun _ : ULift.{u} (Fin 2) => 1)).card ≤ 2 := by
    have hsubset : Finset.univ.image (fun _ : ULift.{u} (Fin 2) => 1) ⊆ ({1} : Finset ℕ) := by
      rw [Finset.image_subset_iff]
      simp
    exact (Finset.card_le_card hsubset).trans (by simp)
  have hden : (1 : ℚ) ≤ density (fun _ : ULift.{u} (Fin 2) => 1) := by
    norm_num [density]
  have hfalse := h (fun _ : ULift.{u} (Fin 2) => 1) (fun _ => by decide) hcard hden
  exact Bool.noConfusion hfalse

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let p := fun _ : ULift.{u} (Fin 1) => 1
  let q := fun _ : ULift.{u} (Fin 1) => 2
  refine ⟨ULift.{u} (Fin 1), p, q, ?_⟩
  exact ScheduleReadout.distinguish (ScheduleReadout.constant_one (⟨0⟩ : ULift.{u} (Fin 1))) (ScheduleReadout.constant_large
    (by simp : Fintype.card (ULift.{u} (Fin 1)) < 2))

noncomputable def family : Registration arena.{u} (type_of% @cover_of_two_periods.{u}) where
  actual := actual
  bridge := by
    simp [arena, actual, ScheduleReadout.actual, realize, ScheduleReadout.readout]
  variation := ⟨by
    intro α inst p hp hc hd
    exact ScheduleReadout.readout_true (cover_of_two_periods p hp hc hd), rejected, rejected_law⟩
  sensitivity := ScheduleReadout.sensitivity arena.Law _ _ rejected_law
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cover_of_two_periods.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.PinwheelCovering.cover_of_two_periods.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity.threshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PinwheelCovering.TeamDensity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end threshold

end Reg.D5.S3.Combinatorics.PinwheelCovering.TeamDensity
