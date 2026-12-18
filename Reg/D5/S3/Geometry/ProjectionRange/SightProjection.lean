import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProjectionRange.SightProjection
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Order.ULift
import Mathlib.Data.Fintype.Card

/-! Source audit of the actual screen projection along a coordinate axis. -/

open scoped BigOperators

noncomputable section
namespace Reg.D5.S3.Geometry.ProjectionRange.SightProjection

open _root_.SightProjection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u v

namespace Principal

abbrev Parameters := Σ I : Type u, Σ K : Type v, Σ _ : Fintype I, Σ _ : DecidableEq I, Σ _ : Field K, I

namespace Parameters
abbrev I (p : Parameters.{u, v}) : Type u := p.1
abbrev K (p : Parameters.{u, v}) : Type v := p.2.1
abbrev finiteIndex (p : Parameters.{u, v}) : Fintype p.I := p.2.2.1
abbrev decidableIndex (p : Parameters.{u, v}) : DecidableEq p.I := p.2.2.2.1
abbrev scalarField (p : Parameters.{u, v}) : Field p.K := p.2.2.2.2.1
abbrev axis (p : Parameters.{u, v}) : p.I := p.2.2.2.2.2
attribute [instance] finiteIndex decidableIndex scalarField
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := p.I
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.I → p.K
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p i => screenAxis (basisAxis p.axis : p.I → p.K) i) (fun e => nomatch e)

def erased : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [f : Fintype I] [e : DecidableEq I] [k : Field K]
    (axis i : I),
    r.readout () ⟨I, K, f, e, k, axis⟩ i = if i = axis then 0 else basisAxis i

private theorem bridge : (type_of% (@principal_axis.{u, v})) ↔ arena.{u, v}.Law actual :=
  Iff.rfl

private def sample : Parameters.{u, v} :=
  ⟨ULift.{u} Bool, ULift.{v} ℚ, inferInstance, inferInstance, inferInstance, ⟨false⟩⟩

private def selected : sample.{u, v}.I := ⟨false⟩
private def across : sample.{u, v}.I := ⟨true⟩

private theorem across_ne : across.{u, v} ≠ selected.{u, v} := by decide

private theorem across_nonzero :
    (basisAxis across.{u, v} : sample.{u, v}.I → sample.{u, v}.K) ≠ 0 := by
  intro he
  have atAcross := congrFun he across
  simp [basisAxis] at atAcross

private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro h
  let p := sample.{u, v}
  have he := @h p.I p.K p.finiteIndex p.decidableIndex p.scalarField selected.{u, v} across.{u, v}
  change (0 : sample.{u, v}.I → sample.{u, v}.K) =
    if across = selected then 0 else basisAxis across at he
  rw [ite_eq_right across_ne] at he
  exact across_nonzero he.symm

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro r
  cases r
  refine ⟨sample, selected, across, ?_⟩
  intro he
  change screenAxis (basisAxis selected : sample.{u, v}.I → sample.{u, v}.K) selected =
    screenAxis (basisAxis selected) across at he
  rw [principal_axis, principal_axis, ite_eq_left rfl, ite_eq_right across_ne] at he
  exact across_nonzero he.symm

def family : Registration arena.{u, v} (type_of% (@principal_axis.{u, v})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@principal_axis.{u, v}), erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@principal_axis.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `SightProjection.principal_axis.__information_unit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.SightProjection.Principal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => screenAxis (basisAxis p.axis : p.I → p.K) i)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.SightProjection
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Principal

private instance : LinearOrder (ULift.{v} ℚ) :=
  LinearOrder.lift' ULift.down ULift.down_injective

private instance : IsStrictOrderedRing (ULift.{v} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

namespace Projection

abbrev Parameters := Σ I : Type u, Σ K : Type v, Σ _ : Fintype I, Σ _ : DecidableEq I, Σ _ : Field K, (I → K)

namespace Parameters
abbrev I (p : Parameters.{u, v}) : Type u := p.1
abbrev K (p : Parameters.{u, v}) : Type v := p.2.1
abbrev finiteIndex (p : Parameters.{u, v}) : Fintype p.I := p.2.2.1
abbrev decidableIndex (p : Parameters.{u, v}) : DecidableEq p.I := p.2.2.2.1
abbrev scalarField (p : Parameters.{u, v}) : Field p.K := p.2.2.2.2.1
abbrev sightline (p : Parameters.{u, v}) : p.I → p.K := p.2.2.2.2.2
attribute [instance] finiteIndex decidableIndex scalarField
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := p.I
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.I → p.K
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p i => screenAxis p.sightline i) (fun e => nomatch e)

def erased : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [f : Fintype I] [e : DecidableEq I] [k : Field K]
    [o : LinearOrder K] [s : IsStrictOrderedRing K] (v : I → K), v ≠ 0 →
    (∀ i, squareSum (r.readout () ⟨I, K, f, e, k, v⟩ i) =
      1 - v i ^ 2 / squareSum v ∧
      (∑ j, screenAxis v i j * v j) = 0) ∧
    (∑ i, v i ^ 2 / squareSum v) = 1 ∧
    (∑ i, squareSum (screenAxis v i)) = (Fintype.card I : K) - 1 ∧
    (¬ ∀ i, squareSum (screenAxis v i) = 1) ∧
    (∀ i, screenAxis v i = 0 ↔ ∃ a : K, a ≠ 0 ∧ v = a • basisAxis i)

private theorem bridge : (type_of% (@projection_laws.{u, v})) ↔ arena.{u, v}.Law actual :=
  Iff.rfl

private def sample : Parameters.{u, v} :=
  ⟨ULift.{u} Bool, ULift.{v} ℚ, inferInstance, inferInstance, inferInstance,
    basisAxis ⟨false⟩⟩

private def selected : sample.{u, v}.I := ⟨false⟩
private def across : sample.{u, v}.I := ⟨true⟩

private theorem across_ne : across.{u, v} ≠ selected.{u, v} := by decide

private theorem nonzero_sightline : sample.{u, v}.sightline ≠ 0 := by
  intro hz
  let i := selected.{u, v}
  have hh := congrFun hz i
  change (basisAxis i : sample.{u, v}.I → sample.{u, v}.K) i = 0 at hh
  simp [basisAxis] at hh

private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro h
  have he := ((@h sample.{u, v}.I sample.{u, v}.K _ _ _ (inferInstanceAs (LinearOrder (ULift.{v} ℚ))) (inferInstanceAs (IsStrictOrderedRing (ULift.{v} ℚ))) sample.{u, v}.sightline nonzero_sightline).1 across).1
  have ha := ((@projection_laws sample.{u, v}.I sample.{u, v}.K _ _ _ (inferInstanceAs (LinearOrder (ULift.{v} ℚ))) (inferInstanceAs (IsStrictOrderedRing (ULift.{v} ℚ))) sample.{u, v}.sightline nonzero_sightline).1 across).1
  change squareSum (0 : sample.{u, v}.I → sample.{u, v}.K) = _ at he
  rw [← ha] at he
  change squareSum (0 : sample.{u, v}.I → sample.{u, v}.K) =
    squareSum (screenAxis (basisAxis selected) across) at he
  rw [principal_axis, ite_eq_right across_ne] at he
  simp [squareSum, basisAxis, Pi.single_apply] at he

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro r
  cases r
  refine ⟨sample, selected, across, ?_⟩
  intro h
  change screenAxis (basisAxis selected : sample.{u, v}.I → sample.{u, v}.K) selected =
    screenAxis (basisAxis selected) across at h
  rw [principal_axis, principal_axis, ite_eq_left rfl, ite_eq_right across_ne] at h
  have hh := congrFun h across
  simp [basisAxis] at hh

def family : Registration arena.{u, v} (type_of% (@projection_laws.{u, v})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@projection_laws.{u, v}), erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@projection_laws.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `SightProjection.projection_laws.__information_unit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.SightProjection.Projection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => screenAxis p.sightline i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.SightProjection
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Projection

namespace Visibility

abbrev Parameters := Σ I : Type u, Σ K : Type v, Σ _ : Field K, Σ _ : LinearOrder K, (I → K)

namespace Parameters
abbrev I (p : Parameters.{u, v}) : Type u := p.1
abbrev K (p : Parameters.{u, v}) : Type v := p.2.1
abbrev scalarField (p : Parameters.{u, v}) : Field p.K := p.2.2.1
abbrev scalarOrder (p : Parameters.{u, v}) : LinearOrder p.K := p.2.2.2.1
abbrev sightline (p : Parameters.{u, v}) : p.I → p.K := p.2.2.2.2
attribute [instance] scalarField scalarOrder
end Parameters

abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := p.I × Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u, v} :=
  realize signature (fun _ p a => decide (visible p.sightline a))
    (fun e => nomatch e)

def erased : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u, v}
  Law r := ∀ {I : Type u} {K : Type v} [k : Field K] [o : LinearOrder K]
    [s : IsStrictOrderedRing K] (v : I → K),
    Nat.card {a // r.readout () ⟨I, K, k, o, v⟩ a = true} = Nat.card {i // v i ≠ 0}

private theorem bridge : (type_of% (@visible_count.{u, v})) ↔ arena.{u, v}.Law actual := by
  simp only [arena, actual, realize, decide_eq_true_eq]

private def sample : Parameters.{u, v} :=
  ⟨ULift.{u} Unit, ULift.{v} ℚ, inferInstance, inferInstance, fun _ => 1⟩

private theorem erased_fails : ¬ arena.{u, v}.Law erased := by
  intro h
  have he := @h sample.{u, v}.I sample.{u, v}.K _ _ (inferInstanceAs (IsStrictOrderedRing (ULift.{v} ℚ))) sample.{u, v}.sightline
  change Nat.card {a : (ULift.{u} Unit × Bool) // false = true} =
    Nat.card {i : ULift.{u} Unit // (1 : ULift.{v} ℚ) ≠ 0} at he
  let : Nonempty {i : ULift.{u} Unit // (1 : ULift.{v} ℚ) ≠ 0} :=
    ⟨⟨⟨()⟩, one_ne_zero⟩⟩
  let : Subsingleton {i : ULift.{u} Unit // (1 : ULift.{v} ℚ) ≠ 0} := inferInstance
  let : IsEmpty {a : (ULift.{u} Unit × Bool) // false = true} :=
    ⟨fun p => Bool.noConfusion p.property⟩
  rw [Nat.card_of_isEmpty, Nat.card_unique] at he
  exact Nat.zero_ne_one he

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro r
  cases r
  refine ⟨sample, (⟨()⟩, true), (⟨()⟩, false), ?_⟩
  intro h
  change decide (visible sample.{u, v}.sightline (⟨()⟩, true)) =
    decide (visible sample.{u, v}.sightline (⟨()⟩, false)) at h
  have yes : visible sample.{u, v}.sightline (⟨()⟩, true) := by decide
  have no : ¬ visible sample.{u, v}.sightline (⟨()⟩, false) := by decide
  exact no (of_decide_eq_true (h.symm.trans (decide_eq_true yes)))

def family : Registration arena.{u, v} (type_of% (@visible_count.{u, v})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@visible_count.{u, v}), erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@visible_count.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `SightProjection.visible_count.__information_unit
  realizationName := `Reg.D5.S3.Geometry.ProjectionRange.SightProjection.Visibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p a => decide (visible p.sightline a)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProjectionRange.SightProjection
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Visibility

end Reg.D5.S3.Geometry.ProjectionRange.SightProjection
