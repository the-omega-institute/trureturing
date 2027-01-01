import D5.S0.Computability.HalfDuplex.ConnectedSender
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The target view is observed. Erasing its distinction from the starting
view destroys the disconnected-pair obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Reg.D5.S0.Computability.HalfDuplex.ConnectedSender

open _root_.D5.S0.Computability.HalfDuplex.ConnectedSender
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.LeanInformationAudit

private abbrev Params := Σ X : Type, Σ Y : Type, Σ R : X → Y → Prop, View R

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Params (fun p => View p.2.2.1) (fun p => View p.2.2.1)

private def actual : Realization signature :=
  realize signature (fun _ _ v => v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ p _ => p.2.2.2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {X Y : Type} (R : X → Y → Prop) (u v : View R),
    (∀ d : Valid R, d.val u = d.val (Q.readout () ⟨X, Y, R, u⟩ v)) ↔
      (graph R).Reachable u v

private def vFalse : View diagonalPairs :=
  .inl ⟨false, ⟨false, rfl⟩⟩

private def vTrue : View diagonalPairs :=
  .inl ⟨true, ⟨true, rfl⟩⟩

private theorem diagonal_not_reachable :
    ¬ (graph diagonalPairs).Reachable vFalse vTrue := by
  intro h
  obtain ⟨d, hd⟩ := diagonal_pairs_nonuniform
  apply hd
  exact (forced_same_iff diagonalPairs vFalse vTrue).mpr h d

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  apply diagonal_not_reachable
  exact (law diagonalPairs vFalse vTrue).mp (fun _ => rfl)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Bool, Bool, diagonalPairs, vFalse⟩, vFalse, vTrue, ?_⟩
  intro h
  change vFalse = vTrue at h
  cases (congrArg (Sum.elim (fun x : LeftView diagonalPairs => x.val)
    (fun y : RightView diagonalPairs => y.val)) h)

def sourceRegistration : Registration arena (type_of% @forced_same_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@forced_same_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@forced_same_iff) (Realization signature) Unit Unit where
  unitName := .str ``forced_same_iff "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.ConnectedSender
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Count

private abbrev CountParams := Σ _ : Type, Type

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    CountParams (fun p => p.1 → p.2 → Prop) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ _ R => Nat.card (Component R)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ {X Y : Type} (R : X → Y → Prop) [fx : Finite X] [fy : Finite Y],
    Nat.card (LocalActions R) = 2 ^ Q.readout () ⟨X, Y⟩ R

private def emptyPairs (_ _ : Bool) : Prop := False

private theorem empty_components :
    Nat.card (Component emptyPairs) = 0 := by
  have : IsEmpty (View emptyPairs) := ⟨fun v => by
    cases v with
    | inl x => obtain ⟨_, h⟩ := x.property; exact h
    | inr y => obtain ⟨_, h⟩ := y.property; exact h⟩
  exact Nat.card_of_isEmpty

private theorem diagonal_components_pos :
    0 < Nat.card (Component diagonalPairs) := by
  classical
  let _ : Finite (LeftView diagonalPairs) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Finite (RightView diagonalPairs) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (LeftView diagonalPairs) := Fintype.ofFinite _
  let _ : Fintype (RightView diagonalPairs) := Fintype.ofFinite _
  let _ : Fintype (View diagonalPairs) := by
    change Fintype (LeftView diagonalPairs ⊕ RightView diagonalPairs)
    infer_instance
  let _ : Nonempty (Component diagonalPairs) :=
    ⟨(graph diagonalPairs).connectedComponentMk vFalse⟩
  exact Nat.card_pos

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law diagonalPairs
  change Nat.card (LocalActions diagonalPairs) = 2 ^ 0 at h
  rw [card_localActions] at h
  have hp := diagonal_components_pos
  have he : 1 < 2 ^ Nat.card (Component diagonalPairs) :=
    Nat.one_lt_pow (by omega) (by decide)
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Bool, Bool⟩, emptyPairs, diagonalPairs, ?_⟩
  intro h
  change Nat.card (Component emptyPairs) = Nat.card (Component diagonalPairs) at h
  rw [empty_components] at h
  have := diagonal_components_pos
  omega

def sourceRegistration : Registration arena (type_of% @card_localActions) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_localActions, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_localActions) (Realization signature) Unit Unit where
  unitName := .str ``card_localActions "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ R => Nat.card (Component R)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.ConnectedSender
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

private def constantValid {X Y : Type} (R : X → Y → Prop) (b : Bool) : Valid R :=
  ⟨fun _ => b, by intro x y h; change b ≠ !b; cases b <;> decide⟩

namespace ThreePairs

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (View threePairs) (fun _ => Valid threePairs) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ u d => d.val u) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ u d => !(d.val u)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Q := ∀ (d : Valid threePairs) (u v : View threePairs),
    Q.readout () u d = d.val v

private def fixedView : View threePairs := .inl ⟨false, ⟨true, Or.inl rfl⟩⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law (constantValid threePairs false) fixedView fixedView
  change true = false at h
  cases h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fixedView, constantValid threePairs false, constantValid threePairs true, ?_⟩
  change false ≠ true
  decide

def sourceRegistration : Registration arena (type_of% @three_pairs_uniform) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_pairs_uniform, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@three_pairs_uniform) (Realization signature) Unit Unit where
  unitName := .str ``three_pairs_uniform "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ u d => d.val u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.ConnectedSender
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreePairs

namespace Diagonal

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    Unit (fun _ => Valid diagonalPairs) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ d => d.val vFalse) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ d => d.val vTrue) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law Q := ∃ d : Valid diagonalPairs, Q.readout () () d ≠ d.val vTrue

private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨d, h⟩
  exact h rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), constantValid diagonalPairs false, constantValid diagonalPairs true, ?_⟩
  change false ≠ true
  decide

def sourceRegistration : Registration arena (type_of% @diagonal_pairs_nonuniform) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@diagonal_pairs_nonuniform, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@diagonal_pairs_nonuniform) (Realization signature) Unit Unit where
  unitName := .str ``diagonal_pairs_nonuniform "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => d.val vFalse) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.HalfDuplex.ConnectedSender
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Diagonal

end Reg.D5.S0.Computability.HalfDuplex.ConnectedSender
