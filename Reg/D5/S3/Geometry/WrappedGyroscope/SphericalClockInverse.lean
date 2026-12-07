import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
open _root_.D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Real

abbrev clockInputSig := SingleDependentReadout.signature Unit (fun _ => Legs) (fun _ => Legs)
def clockInputActual : Realization clockInputSig := realize clockInputSig (fun _ _ x => x) (fun e => nomatch e)
def clockInputErased : Realization clockInputSig := realize clockInputSig (fun _ _ _ => (0,0)) (fun e => nomatch e)
private theorem clockInputDepends : ObservationalDependence clockInputSig clockInputActual := by
  intro _
  refine ⟨(),(0,0),(1,0),?_⟩
  change ((0,0):Legs)≠(1,0)
  norm_num

abbrev clockInputArena : Arena where
  signature := clockInputSig
  Law observer := ∀ (x : Legs) (_hx : admissible x),
    recover (clock (observer.readout () () x)) (angle x)=x ∧
    ∀ y : Legs, admissible y → below x y →
      (x.1≤y.1 ∧ y.2≤x.2) ∧
      ((clock x<clock y ∨ angle x<angle y) → x.1<y.1 ∧ y.2<x.2)

private theorem clockInputFails : ¬ clockInputArena.Law clockInputErased := by
  intro h
  let v : Legs := (2*π/3,2*π/3)
  have hv : admissible v := by unfold admissible; dsimp [v]; constructor <;> first | linarith [pi_pos] | exact ⟨le_rfl,by linarith [pi_pos]⟩
  have e := congrArg clock (h v hv).1
  simp [clockInputErased,realize,clock,recover,v] at e
  linarith [pi_pos]

def clockInputEvidence : Registration clockInputArena (type_of% (@inverse_order)) where
  actual := clockInputActual
  bridge := Iff.rfl
  variation := ⟨@inverse_order,clockInputErased,clockInputFails⟩
  sensitivity := SingleDependentReadout.sensitivity clockInputArena.Law clockInputActual clockInputErased clockInputFails
  dependence := clockInputDepends

def clockInputRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@inverse_order) (Realization clockInputSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse.inverse_order.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse.clockInputEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨clockInputArena⟩
  objectArena := .source ⟨clockInputArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source clockInputArena ⟨clockInputEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize clockInputSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the clockInput.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","arg","fn","arg","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev cornerSig := SingleDependentReadout.signature Unit (fun _ => Legs) (fun _ => Legs)
def cornerActual : Realization cornerSig := realize cornerSig (fun _ _ x => x) (fun e => nomatch e)
def cornerErased : Realization cornerSig := realize cornerSig (fun _ _ _ => (0,0)) (fun e => nomatch e)
private theorem cornerDepends : ObservationalDependence cornerSig cornerActual := by
  intro _
  refine ⟨(),(0,0),(1,0),?_⟩
  change ((0,0):Legs)≠(1,0)
  norm_num

abbrev cornerArena : Arena where
  signature := cornerSig
  Law observer := ∀ (l u : Legs) (_hl : admissible l) (_hu : admissible u) (_ord : below l u),
    inBox l u (observer.readout () () l) ∧ inBox l u u ∧
    (∀ x : Legs, inBox l u x → l.1≤x.1 ∧ x.1≤u.1 ∧ u.2≤x.2 ∧ x.2≤l.2) ∧
    (∀ x : Legs, inBox l u x → error (center l u) x ≤ radius l u) ∧
    (∀ r : ℝ, (∃ e : Legs, ∀ x : Legs, inBox l u x → error e x ≤ r) ↔ radius l u ≤ r) ∧
    (∀ L η : ℝ, clock l ≤ L → L ≤ clock u → angle l ≤ η → η ≤ angle u →
      ∃! x : Legs, admissible x ∧ clock x = L ∧ angle x = η) ∧
    radius l u = (u.1-l.1)/2 ∧
    (∀ e : Legs, (∀ x : Legs, inBox l u x → error e x ≤ radius l u) ↔
      e.1 = (center l u).1 ∧ l.2-radius l u ≤ e.2 ∧ e.2 ≤ u.2+radius l u) ∧
    (u.2+radius l u) - (l.2-radius l u) = clock u-clock l

private theorem cornerFails : ¬ cornerArena.Law cornerErased := by
  intro h
  let v : Legs := (2*π/3,2*π/3)
  have hv : admissible v := by unfold admissible; dsimp [v]; constructor <;> first | linarith [pi_pos] | exact ⟨le_rfl,by linarith [pi_pos]⟩
  have e := (h v v hv hv ⟨le_rfl,le_rfl⟩).1.1.1
  change π/2 < 0 at e
  linarith [pi_pos]

def cornerEvidence : Registration cornerArena (type_of% (@sharp_box)) where
  actual := cornerActual
  bridge := Iff.rfl
  variation := ⟨@sharp_box,cornerErased,cornerFails⟩
  sensitivity := SingleDependentReadout.sensitivity cornerArena.Law cornerActual cornerErased cornerFails
  dependence := cornerDepends

def cornerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_box) (Realization cornerSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse.sharp_box.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse.cornerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cornerArena⟩
  objectArena := .source ⟨cornerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cornerArena ⟨cornerEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cornerSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the corner.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.WrappedGyroscope.SphericalClockInverse
