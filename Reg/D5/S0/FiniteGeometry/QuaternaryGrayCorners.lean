import LeanInformationAuditInterface.Contract.Registration
import D5.S0.FiniteGeometry.QuaternaryGrayCorners
import Reg.Support.DependentFamily

/-! Interventions on the word distance and the high-bit projection. -/

namespace Reg.D5.S0.FiniteGeometry.QuaternaryGrayCorners

open _root_.D5.S0.FiniteGeometry.QuaternaryGrayCorners
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section
universe u

private abbrev Axis := ULift.{u} Unit

private abbrev metric : Signature where
  Params := Σ I : Type u, Σ _ : Fintype I, I → Fin 4
  State p := p.1 → Fin 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def measured : Realization metric.{u} :=
  realize metric (fun _ p y => @lee p.1 p.2.1 p.2.2 y) (fun e => nomatch e)

private def constantOne : Realization metric.{u} :=
  realize metric (fun _ _ _ => 1) (fun e => nomatch e)

private theorem distance_varies : ObservationalDependence metric.{u} measured := by
  intro _
  refine ⟨⟨Axis.{u}, inferInstance, fun _ => 0⟩, fun _ => 0, fun _ => 1, ?_⟩
  change lee (fun _ : Axis.{u} => 0) (fun _ => 0) ≠ lee (fun _ : Axis.{u} => 0) (fun _ => 1)
  simp [lee, Finset.univ_unique]

private abbrev high : Signature where
  Params := Type u
  State I := I → Fin 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ I := I → Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed : Realization high.{u} :=
  realize high (fun _ I x => (gray I x).1) (fun e => nomatch e)

private def zeroWord : Realization high.{u} :=
  realize high (fun _ _ _ _ => false) (fun e => nomatch e)

private theorem high_varies : ObservationalDependence high.{u} observed := by
  intro _
  refine ⟨Axis.{u}, fun _ => 0, fun _ => 2, ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun h (ULift.up ()))

namespace Distance

private abbrev arena : Arena where
  signature := metric.{u}
  Law R := ∀ {I : Type u} [Fintype I] (x y : I → Fin 4),
    R.readout () ⟨I, inferInstance, x⟩ y =
      hammingDist (gray I x).1 (gray I y).1 + hammingDist (gray I x).2 (gray I y).2

private theorem rejected : ¬ arena.{u}.Law constantOne := by
  intro h
  have bad := h (fun _ : Axis.{u} => 0) (fun _ => 0)
  simp [constantOne, realize] at bad

def evidence : Registration arena.{u} (type_of% @gray_distance.{u}) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@gray_distance, constantOne, rejected⟩
  sensitivity := ⟨fun i => ⟨constantOne, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected⟩, fun e => nomatch e⟩
  dependence := distance_varies

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gray_distance.{u}) (Realization metric.{u}) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.QuaternaryGrayCorners.gray_distance.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.QuaternaryGrayCorners.Distance.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize metric (fun _ p y => @lee p.1 p.2.1 p.2.2 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.QuaternaryGrayCorners
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distance

namespace Isometry

/-- The finite enumeration is local to the distance clause, after the first word. -/
private abbrev turnedMetric : Signature where
  Params := Σ I : Type u, Σ _ : I → Fin 4, Fintype I
  State p := p.1 → Fin 4
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def originalDistance : Realization turnedMetric.{u} :=
  realize turnedMetric (fun _ p y => @lee p.1 p.2.2 p.2.1 y) (fun e => nomatch e)

private def one : Realization turnedMetric.{u} :=
  realize turnedMetric (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := turnedMetric.{u}
  Law R := ∀ {I : Type u} (x : I → Fin 4),
    (∀ [Fintype I] (y : I → Fin 4), lee (turn x) (turn y) = R.readout () ⟨I, x, inferInstance⟩ y) ∧
    ((∀ i, 2 ≤ (turn x i).val) ↔ ∀ i, (x i).val / 2 = (x i).val % 2)

private theorem rejected : ¬ arena.{u}.Law one := by
  intro h
  have bad := (h (fun _ : Axis.{u} => 0)).1 (fun _ => 0)
  rw [gray_distance] at bad
  simp [one, realize] at bad

def evidence : Registration arena.{u} (type_of% @turn_geometry.{u}) where
  actual := originalDistance
  bridge := Iff.rfl
  variation := ⟨@turn_geometry, one, rejected⟩
  sensitivity := ⟨fun i => ⟨one, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨Axis.{u}, fun _ => 0, inferInstance⟩, fun _ => 0, fun _ => 1, ?_⟩
    change lee (fun _ : Axis.{u} => 0) (fun _ => 0) ≠ lee (fun _ : Axis.{u} => 0) (fun _ => 1)
    simp [lee, Finset.univ_unique]

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@turn_geometry.{u}) (Realization turnedMetric.{u}) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.QuaternaryGrayCorners.turn_geometry.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.QuaternaryGrayCorners.Isometry.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize turnedMetric (fun _ p y => @lee p.1 p.2.2 p.2.1 y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.QuaternaryGrayCorners
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Isometry

namespace Rotation

private abbrev arena : Arena where
  signature := high.{u}
  Law R := ∀ {I : Type u} (x : I → Fin 4),
    gray I (turn x) = (fun i => !(gray I x).2 i, R.readout () I x)

private theorem rejected : ¬ arena.{u}.Law zeroWord := by
  intro h
  have bad := h (fun _ : Axis.{u} => 2)
  exact Bool.false_ne_true (congrFun (congrArg Prod.snd bad) (ULift.up ())).symm

def evidence : Registration arena.{u} (type_of% @gray_turn.{u}) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨@gray_turn, zeroWord, rejected⟩
  sensitivity := ⟨fun i => ⟨zeroWord, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected⟩, fun e => nomatch e⟩
  dependence := high_varies

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gray_turn.{u}) (Realization high.{u}) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.QuaternaryGrayCorners.gray_turn.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.QuaternaryGrayCorners.Rotation.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize high (fun _ I x => (gray I x).1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.QuaternaryGrayCorners
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rotation

namespace Corner

private abbrev arena : Arena where
  signature := high.{u}
  Law R := ∀ {I : Type u} (x : I → Fin 4) (s : I → Bool),
    ((∀ i, 1 ≤ (x i).val ∧ (x i).val ≤ 2) ∧ R.readout () I x = s) ↔
      x = (fun i => if s i then 2 else 1)

private theorem rejected : ¬ arena.{u}.Law zeroWord := by
  intro h
  have bad := ((h (fun _ : Axis.{u} => 2) (fun _ => true)).mpr rfl).2
  exact Bool.false_ne_true (congrFun bad (ULift.up ()))

def evidence : Registration arena.{u} (type_of% @middle_corner.{u}) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨@middle_corner, zeroWord, rejected⟩
  sensitivity := ⟨fun i => ⟨zeroWord, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected⟩, fun e => nomatch e⟩
  dependence := high_varies

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@middle_corner.{u}) (Realization high.{u}) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.QuaternaryGrayCorners.middle_corner.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.QuaternaryGrayCorners.Corner.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize high (fun _ I x => (gray I x).1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.QuaternaryGrayCorners
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Corner

end

end Reg.D5.S0.FiniteGeometry.QuaternaryGrayCorners
