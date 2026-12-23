import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Lorentz.SharedNullHolonomyClock
import Reg.Support.SingleDependentReadout

/-! Bind the Hermitian clock pencil and its shared minimax trace excess. -/

open _root_.D5.S3.Geometry.Lorentz.SharedNullHolonomyClock
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.SharedNullHolonomyClock

namespace Pencil

private abbrev Params := Σ _ : Bool, Σ _ : ℂ, Σ _ : ℂ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℂ) (fun _ => ℂ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (upper : Bool) (z w : ℂ) (u v : ℝ) (t : ℂ),
    R.readout () ⟨upper, z, w, u, v⟩ t =
      (clockDet u v w : ℂ) * (t ^ 2 - 2 * t + 1) -
        ((‖z‖ ^ 2 * (if upper then u else v) ^ 2 : ℝ) : ℂ) * t

private def actual : Realization signature :=
  realize signature (fun _ p t =>
    clockPencil (inverseShear p.1 p.2.1) (clock p.2.2.2.1 p.2.2.2.2 p.2.2.1) t)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law true 0 0 1 1 0
  change (0 : ℂ) = (clockDet 1 1 0 : ℂ) * (0 ^ 2 - 2 * 0 + 1) -
    ((‖(0 : ℂ)‖ ^ 2 * (if true then (1 : ℝ) else 1) ^ 2 : ℝ) : ℂ) * 0 at h
  norm_num [clockDet] at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨true, 0, 0, 1, 1⟩, 0, 1, ?_⟩
  change clockPencil (inverseShear true 0) (clock 1 1 0) 0 ≠
    clockPencil (inverseShear true 0) (clock 1 1 0) 1
  rw [null_shear_clock_pencil, null_shear_clock_pencil]
  norm_num [clockDet]

def family : Registration arena (type_of% @null_shear_clock_pencil) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨null_shear_clock_pencil, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@null_shear_clock_pencil) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Geometry.Lorentz.SharedNullHolonomyClock "null_shear_clock_pencil") "audit"
  realizationName := `Reg.D5.S3.Geometry.Lorentz.SharedNullHolonomyClock.Pencil.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p t =>
    clockPencil (inverseShear p.1 p.2.1) (clock p.2.2.2.1 p.2.2.2.2 p.2.2.1) t)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.SharedNullHolonomyClock
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pencil

namespace Minimax

private abbrev Params := Σ _ : ℂ, Σ _ : ℂ, Σ _ : ℝ, ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Params (fun _ => ℂ) (fun _ => ℝ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b : ℂ) (u v : ℝ) (w : ℂ),
    a ≠ 0 → b ≠ 0 → 0 < u → 0 < v → 0 < clockDet u v w →
    ‖a‖ * ‖b‖ ≤ R.readout () ⟨a, b, u, v⟩ w ∧
      (R.readout () ⟨a, b, u, v⟩ w = ‖a‖ * ‖b‖ ↔ w = 0 ∧ ‖a‖ * u = ‖b‖ * v)

private def actual : Realization signature :=
  realize signature (fun _ p w => sharedClockParameter p.1 p.2.1 w p.2.2.1 p.2.2.2)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law 1 1 1 1 0 one_ne_zero one_ne_zero zero_lt_one zero_lt_one
    (by norm_num [clockDet])).1
  change ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ ≤ (0 : ℝ) at h
  norm_num at h

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 1, 1⟩, 0, 1 / 2, ?_⟩
  change sharedClockParameter 1 1 0 1 1 ≠ sharedClockParameter 1 1 (1 / 2) 1 1
  have h0 := (shared_clock_minimum 1 1 1 1 0 one_ne_zero one_ne_zero zero_lt_one
    zero_lt_one (by norm_num [clockDet])).2.mpr ⟨rfl, rfl⟩
  have hw : 0 < clockDet 1 1 (1 / 2) := by norm_num [clockDet, norm_div]
  have h1 := (shared_clock_minimum 1 1 1 1 (1 / 2) one_ne_zero one_ne_zero
    zero_lt_one zero_lt_one hw).2
  intro heq
  have h := h1.mp (heq ▸ h0)
  norm_num at h

def family : Registration arena (type_of% @shared_clock_minimum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨shared_clock_minimum, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_clock_minimum) (Realization signature) Unit Unit where
  unitName := .str
    (.str `D5.S3.Geometry.Lorentz.SharedNullHolonomyClock "shared_clock_minimum") "audit"
  realizationName := `Reg.D5.S3.Geometry.Lorentz.SharedNullHolonomyClock.Minimax.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p w =>
    sharedClockParameter p.1 p.2.1 w p.2.2.1 p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.SharedNullHolonomyClock
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Minimax

end Reg.D5.S3.Geometry.Lorentz.SharedNullHolonomyClock
