import D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audits for the consecutive odd-winding readouts. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout

open _root_.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

abbrev windingSignature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => UnitAddCircle) (fun _ => ℝ)

def windingActual : Realization windingSignature :=
  realize windingSignature (fun _ m x => readoutNorm m x) (fun e => nomatch e)

private def windingZero : Realization windingSignature :=
  realize windingSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem windingDepends : ObservationalDependence windingSignature windingActual := by
  intro _
  let x : UnitAddCircle := ↑(((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) + 1))
  obtain ⟨_, _, hleft, hmid, hright⟩ := extremal_phase_readings (m := 2) (by decide)
  refine ⟨2, x, 0, ?_⟩
  change max ‖(2 * (2 : ℕ) - 1) • x‖
    (max ‖(2 * (2 : ℕ) + 1) • x‖ ‖(2 * (2 : ℕ) + 3) • x‖) ≠ readoutNorm 2 0
  rw [hleft, hmid, hright]
  norm_num [readoutNorm]

abbrev inverseArena : Arena where
  signature := windingSignature
  Law R := ∀ {m : ℕ}, 0 < m →
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : UnitAddCircle, ‖x‖ ≤ C * R.readout () m x} (m : ℝ)

private theorem inverseZeroFails : ¬ inverseArena.Law windingZero := by
  intro law
  let x : UnitAddCircle := ↑(((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) + 1))
  have h := (law (m := 2) (by decide)).1.2 x
  change ‖x‖ ≤ (2 : ℝ) * 0 at h
  rw [mul_zero, norm_le_zero_iff] at h
  exact (extremal_phase_readings (m := 2) (by decide)).1 h

def inverseEvidence : Registration inverseArena (type_of% @sharp_inverse_factor) where
  actual := windingActual
  bridge := Iff.rfl
  variation := ⟨@sharp_inverse_factor, windingZero, inverseZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity inverseArena.Law
    windingActual windingZero inverseZeroFails
  dependence := windingDepends

abbrev phaseArena : Arena where
  signature := windingSignature
  Law R := ∀ {m : ℕ}, 2 ≤ m → ∀ x : UnitAddCircle,
    ‖x‖ = (m : ℝ) * R.readout () m x ↔
      x = 0 ∨ x = (↑((m : ℝ) / (2 * m + 1)) : UnitAddCircle) ∨
        x = -(↑((m : ℝ) / (2 * m + 1)) : UnitAddCircle)

private theorem phaseZeroFails : ¬ phaseArena.Law windingZero := by
  intro law
  let x : UnitAddCircle := ↑(((2 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ) + 1))
  have h := (law (m := 2) (by decide) x).2 (Or.inr (Or.inl rfl))
  change ‖x‖ = (2 : ℝ) * 0 at h
  rw [mul_zero, norm_eq_zero] at h
  exact (extremal_phase_readings (m := 2) (by decide)).1 h

def phaseEvidence : Registration phaseArena (type_of% @phase_eq_iff_of_two_le) where
  actual := windingActual
  bridge := Iff.rfl
  variation := ⟨@phase_eq_iff_of_two_le, windingZero, phaseZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity phaseArena.Law
    windingActual windingZero phaseZeroFails
  dependence := windingDepends

def inverseAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    @sharp_inverse_factor (Realization windingSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.inverseUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.inverseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨inverseArena⟩
  objectArena := .source ⟨inverseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source inverseArena ⟨inverseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize windingSignature (fun _ m x => readoutNorm m x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


def phaseAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    @phase_eq_iff_of_two_le (Realization windingSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.phaseUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.phaseEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨phaseArena⟩
  objectArena := .source ⟨phaseArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source phaseArena ⟨phaseEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize windingSignature (fun _ m x => readoutNorm m x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



abbrev unitWindingSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => UnitAddCircle) (fun _ => ℝ)

def unitWindingActual : Realization unitWindingSignature :=
  realize unitWindingSignature (fun _ _ x => readoutNorm 1 x) (fun e => nomatch e)

private def circleZero : Realization unitWindingSignature :=
  realize unitWindingSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev unitWindingArena : Arena where
  signature := unitWindingSignature
  Law R := ∀ x : UnitAddCircle,
    ‖x‖ = R.readout () () x ↔
      ‖x‖ = 0 ∨ ‖x‖ = 1 / 4 ∨ ‖x‖ ∈ Set.Icc (1 / 3) (1 / 2)

private theorem unitWindingZeroFails : ¬ unitWindingArena.Law circleZero := by
  intro law
  let x : UnitAddCircle := ↑(((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1))
  have hnorm : ‖x‖ = 1 / 3 := by
    have h := (extremal_phase_readings (m := 1) Nat.one_pos).2.1
    change ‖x‖ = ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1) at h
    norm_num at h ⊢
    exact h
  have h := (law x).2 (Or.inr (Or.inr ⟨by rw [hnorm], by rw [hnorm]; norm_num⟩))
  change ‖x‖ = 0 at h
  rw [hnorm] at h
  norm_num at h

private theorem unitWindingDepends :
    ObservationalDependence unitWindingSignature unitWindingActual := by
  intro _
  let x : UnitAddCircle := ↑(((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1))
  obtain ⟨_, _, hleft, hmid, hright⟩ := extremal_phase_readings (m := 1) Nat.one_pos
  refine ⟨(), x, 0, ?_⟩
  change max ‖(2 * (1 : ℕ) - 1) • x‖
    (max ‖(2 * (1 : ℕ) + 1) • x‖ ‖(2 * (1 : ℕ) + 3) • x‖) ≠ readoutNorm 1 0
  rw [hleft, hmid, hright]
  norm_num [readoutNorm]

def unitWindingEvidence : Registration unitWindingArena (type_of% unit_winding_phase_eq_iff) where
  actual := unitWindingActual
  bridge := Iff.rfl
  variation := ⟨unit_winding_phase_eq_iff, circleZero, unitWindingZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity unitWindingArena.Law
    unitWindingActual circleZero unitWindingZeroFails
  dependence := unitWindingDepends

def radiusActual : Realization unitWindingSignature :=
  realize unitWindingSignature (fun _ _ x => ‖x‖) (fun e => nomatch e)

abbrev extremalArena : Arena where
  signature := unitWindingSignature
  Law R := ∀ {m : ℕ}, 0 < m →
    let x : UnitAddCircle := ↑((m : ℝ) / (2 * m + 1))
    x ≠ 0 ∧ R.readout () () x = (m : ℝ) / (2 * m + 1) ∧
      ‖(2 * m - 1) • x‖ = 1 / (2 * (m : ℝ) + 1) ∧
      ‖(2 * m + 1) • x‖ = 0 ∧
      ‖(2 * m + 3) • x‖ = 1 / (2 * (m : ℝ) + 1)

private theorem extremalZeroFails : ¬ extremalArena.Law circleZero := by
  intro law
  have h := (law (m := 1) Nat.one_pos).2.1
  change (0 : ℝ) = ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1) at h
  norm_num at h

private theorem radiusDepends : ObservationalDependence unitWindingSignature radiusActual := by
  intro _
  let x : UnitAddCircle := ↑(((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 1))
  refine ⟨(), x, 0, ?_⟩
  change ‖x‖ ≠ ‖(0 : UnitAddCircle)‖
  rw [norm_zero, norm_ne_zero_iff]
  exact (extremal_phase_readings (m := 1) Nat.one_pos).1

def extremalEvidence : Registration extremalArena (type_of% @extremal_phase_readings) where
  actual := radiusActual
  bridge := Iff.rfl
  variation := ⟨@extremal_phase_readings, circleZero, extremalZeroFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity extremalArena.Law
    radiusActual circleZero extremalZeroFails
  dependence := radiusDepends

abbrev rowSignature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ) (fun _ => ℤ)

def rowActual : Realization rowSignature :=
  realize rowSignature (fun _ _ u => |u|) (fun e => nomatch e)

private def rowBad : Realization rowSignature :=
  realize rowSignature (fun _ _ _ => 4) (fun e => nomatch e)

private theorem rowDepends : ObservationalDependence rowSignature rowActual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change |(0 : ℤ)| ≠ |(1 : ℤ)|
  decide

abbrev oddRowArena : Arena where
  signature := rowSignature
  Law R := ∀ (h : ℕ) (u v w : ℤ),
    ((2 * ((2 * h + 1 : ℕ) : ℤ) - 1) * u +
      (2 * ((2 * h + 1 : ℕ) : ℤ) + 1) * v +
      (2 * ((2 * h + 1 : ℕ) : ℤ) + 3) * w = 1 ∧
      R.readout () () u + |v| + |w| = (2 * h + 1 : ℕ)) ↔
      (u, v, w) = ((h : ℤ) + 1, 0, -(h : ℤ))

private theorem oddRowBadFails : ¬ oddRowArena.Law rowBad := by
  intro law
  have h := ((law 0 1 0 0).2 rfl).2
  change (4 : ℤ) + |(0 : ℤ)| + |(0 : ℤ)| = ((2 * 0 + 1 : ℕ) : ℤ) at h
  norm_num at h

def oddRowEvidence : Registration oddRowArena (type_of% odd_minimizing_row) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨odd_minimizing_row, rowBad, oddRowBadFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity oddRowArena.Law
    rowActual rowBad oddRowBadFails
  dependence := rowDepends

abbrev evenRowArena : Arena where
  signature := rowSignature
  Law R := ∀ {h : ℕ}, 0 < h → ∀ u v w : ℤ,
    ((2 * ((2 * h : ℕ) : ℤ) - 1) * u +
      (2 * ((2 * h : ℕ) : ℤ) + 1) * v +
      (2 * ((2 * h : ℕ) : ℤ) + 3) * w = 1 ∧
      R.readout () () u + |v| + |w| = (2 * h + 1 : ℕ)) ↔
      (u, v, w) = ((h : ℤ), 1, -(h : ℤ)) ∨
      (u, v, w) = ((h : ℤ) + 1, -1, 1 - (h : ℤ)) ∨
      (u, v, w) = (-(h : ℤ) - 1, 0, (h : ℤ))

private theorem evenRowBadFails : ¬ evenRowArena.Law rowBad := by
  intro law
  have h := ((law (h := 1) Nat.one_pos 1 1 (-1)).2 (Or.inl rfl)).2
  change (4 : ℤ) + |(1 : ℤ)| + |(-1 : ℤ)| = ((2 * 1 + 1 : ℕ) : ℤ) at h
  norm_num at h

def evenRowEvidence : Registration evenRowArena (type_of% @even_minimizing_rows) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@even_minimizing_rows, rowBad, evenRowBadFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity evenRowArena.Law
    rowActual rowBad evenRowBadFails
  dependence := rowDepends

abbrev minimumRowArena : Arena where
  signature := rowSignature
  Law R := ∀ {m : ℕ}, 0 < m →
    IsLeast {C : ℤ | ∃ u v w : ℤ,
      (2 * (m : ℤ) - 1) * u + (2 * (m : ℤ) + 1) * v + (2 * (m : ℤ) + 3) * w = 1 ∧
      R.readout () () u + |v| + |w| = C} (2 * ((m / 2 : ℕ) : ℤ) + 1)

private theorem minimumRowBadFails : ¬ minimumRowArena.Law rowBad := by
  intro law
  obtain ⟨u, v, w, _, h⟩ := (law (m := 1) Nat.one_pos).1
  change (4 : ℤ) + |v| + |w| = 2 * (((1 / 2 : ℕ) : ℕ) : ℤ) + 1 at h
  have hv := abs_nonneg v
  have hw := abs_nonneg w
  norm_num at h
  omega

def minimumRowEvidence : Registration minimumRowArena (type_of% @minimum_integer_row_cost) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@minimum_integer_row_cost, rowBad, minimumRowBadFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity minimumRowArena.Law
    rowActual rowBad minimumRowBadFails
  dependence := rowDepends

def unitWindingAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    unit_winding_phase_eq_iff (Realization unitWindingSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.unitWindingUnit
  realizationName :=
    `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.unitWindingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨unitWindingArena⟩
  objectArena := .source ⟨unitWindingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unitWindingArena ⟨unitWindingEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unitWindingSignature (fun _ _ x => readoutNorm 1 x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



def extremalAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    @extremal_phase_readings (Realization unitWindingSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.extremalUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.extremalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨extremalArena⟩
  objectArena := .source ⟨extremalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source extremalArena ⟨extremalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize unitWindingSignature (fun _ _ x => ‖x‖)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



def oddRowAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    odd_minimizing_row (Realization rowSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.oddRowUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.oddRowEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨oddRowArena⟩
  objectArena := .source ⟨oddRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source oddRowArena ⟨oddRowEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ u => |u|)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



def evenRowAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    @even_minimizing_rows (Realization rowSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.evenRowUnit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.evenRowEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨evenRowArena⟩
  objectArena := .source ⟨evenRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source evenRowArena ⟨evenRowEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ u => |u|)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



def minimumRowAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    @minimum_integer_row_cost (Realization rowSignature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.minimumRowUnit
  realizationName :=
    `Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout.minimumRowEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨minimumRowArena⟩
  objectArena := .source ⟨minimumRowArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumRowArena ⟨minimumRowEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ _ u => |u|)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end
end Reg.D5.S3.Geometry.AngularReadouts.ConsecutiveOddPhaseReadout
