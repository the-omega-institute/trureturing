import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the repeated-order parameter and common scalar. -/

namespace Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder

open _root_.D5.S3.Quantum.Dynamics.TwoPulseOrder
open _root_.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Quaternion

noncomputable section

private def i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

private theorem hi : IsUnitPure i := ⟨rfl, by norm_num [i, normSq_def']⟩
private theorem hj : IsUnitPure j := ⟨rfl, by norm_num [j, normSq_def']⟩

abbrev PulsePair := (ℍ[ℝ] × ℍ[ℝ]) × (ℝ × ℝ)

abbrev horizonSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature PulsePair (fun _ => ℕ) (fun _ => ℝ)

def horizonReadout : Realization horizonSignature :=
  realize horizonSignature
    (fun _ p n => repeatedParameter (pulse p.1.2 p.2.2 * pulse p.1.1 p.2.1)
      (pulse p.1.1 p.2.1 * pulse p.1.2 p.2.2) n) (fun e => nomatch e)

private theorem horizon_dependence : ObservationalDependence horizonSignature horizonReadout := by
  intro _
  refine ⟨((i, j), (Real.pi, Real.pi)), 0, 1, ?_⟩
  have h0 : repeatedParameter (pulse j Real.pi * pulse i Real.pi)
      (pulse i Real.pi * pulse j Real.pi) 0 = 0 := by simp [repeatedParameter]
  have h1 : repeatedParameter (pulse j Real.pi * pulse i Real.pi)
      (pulse i Real.pi * pulse j Real.pi) 1 = 1 := by
    norm_num [repeatedParameter, pulse, Real.sin_pi_div_two, Real.cos_pi_div_two,
      i, j, normSq_def', re_mul, imI_mul, imJ_mul, imK_mul]
  change repeatedParameter _ _ 0 ≠ repeatedParameter _ _ 1
  rw [h0, h1]
  exact zero_ne_one

abbrev areaSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ((ℍ[ℝ] × ℍ[ℝ]) × ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

def orderReadout : Realization areaSignature :=
  realize areaSignature (fun _ p β => orderParameter p.1.1 p.1.2 p.2 β)
    (fun e => nomatch e)

private theorem order_dependence : ObservationalDependence areaSignature orderReadout := by
  intro _
  refine ⟨((i, j), Real.pi), 0, Real.pi, ?_⟩
  change orderParameter i j Real.pi 0 ≠ orderParameter i j Real.pi Real.pi
  norm_num [orderParameter, areaFactor, axisDot, i, j, Real.sin_pi_div_two]

def areaReadout : Realization areaSignature :=
  realize areaSignature (fun _ p β => (pulse p.1.2 β * pulse p.1.1 p.2).re)
    (fun e => nomatch e)

private theorem area_dependence : ObservationalDependence areaSignature areaReadout := by
  intro _
  refine ⟨((i, j), 0), 0, Real.pi, ?_⟩
  change (pulse j 0 * pulse i 0).re ≠ (pulse j Real.pi * pulse i 0).re
  norm_num [pulse, Real.sin_pi_div_two, Real.cos_pi_div_two]

namespace Geometry

def rejected : Realization horizonSignature :=
  realize horizonSignature (fun _ _ _ => (2 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := horizonSignature
  Law r := ∀ (u v : ℍ[ℝ]), IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (n : ℕ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let C := star (P ^ n) * Q ^ n
    let τ := r.readout () ((u, v), (α, β)) n
    0 ≤ τ ∧ τ ≤ 1 ∧ C.re = 1 - 2 * τ ∧ normSq C.im = 4 * τ * (1 - τ) ∧
    (C = 1 ↔ τ = 0) ∧ (C = -1 ↔ τ = 1) ∧
    (∃ x, IsUnitPure x ∧ outputChordSq (P ^ n) (Q ^ n) x = 16 * τ * (1 - τ)) ∧
    (∀ x, IsUnitPure x →
      outputChordSq (P ^ n) (Q ^ n) x = 4 * (normSq C.im - axisDot C.im x ^ 2) ∧
      outputChordSq (P ^ n) (Q ^ n) x ≤ 16 * τ * (1 - τ) ∧
      (outputChordSq (P ^ n) (Q ^ n) x = 16 * τ * (1 - τ) ↔ axisDot C.im x = 0) ∧
      (outputChordSq (P ^ n) (Q ^ n) x = 0 ↔
        C.im = 0 ∨ x = (Real.sqrt (normSq C.im))⁻¹ • C.im ∨
          x = -(Real.sqrt (normSq C.im))⁻¹ • C.im)) ∧
    ((∀ x, IsUnitPure x → Q ^ n * x * star (Q ^ n) = P ^ n * x * star (P ^ n)) ↔
      τ = 0 ∨ τ = 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law i j hi hj 0 0 0).2.1
  norm_num [rejected, realize] at h

def source_registration : Registration arena (type_of% @repeated_order_geometry) where
  actual := horizonReadout
  bridge := Iff.rfl
  variation := ⟨@repeated_order_geometry, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := horizon_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@repeated_order_geometry) (Realization horizonSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.repeated_order_geometry.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.Geometry.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some horizonReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4, 5]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 6
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Geometry

namespace Phase

def rejected : Realization areaSignature :=
  realize areaSignature (fun _ _ _ => (2 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ (u v : ℍ[ℝ]), IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ) (n : ℕ),
    let P := pulse v β * pulse u α
    let Q := pulse u α * pulse v β
    let a := P.re
    let t := r.readout () ((u, v), α) β
    Q.re = a ∧
    a = Real.cos (α / 2) * Real.cos (β / 2) -
      Real.sin (α / 2) * Real.sin (β / 2) * axisDot u v ∧
    -1 ≤ a ∧ a ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 - a ^ 2 ∧
    ((a = -1 ∨ a = 1) → P = Q ∧ repeatedParameter P Q n = 0) ∧
    (-1 < a → a < 1 →
      repeatedParameter P Q n = t / (1 - a ^ 2) * Real.sin (n * Real.arccos a) ^ 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := (law i j hi hj 0 0 0).2.2.2.2.2.1
  change (2 : ℝ) ≤ 1 - (pulse j 0 * pulse i 0).re ^ 2 at h
  nlinarith [sq_nonneg (pulse j 0 * pulse i 0).re]

def source_registration : Registration arena (type_of% @repeated_order_phase) where
  actual := orderReadout
  bridge := Iff.rfl
  variation := ⟨@repeated_order_phase, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := order_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@repeated_order_phase) (Realization areaSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.repeated_order_phase.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.Phase.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some orderReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Phase

namespace HalfTurns

def rejected : Realization areaSignature :=
  realize areaSignature (fun _ _ _ => (1 / 2 : ℝ)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := areaSignature
  Law r := ∀ (u v : ℍ[ℝ]), IsUnitPure u → IsUnitPure v → ∀ (α β : ℝ),
    let a := r.readout () ((u, v), α) β
    (-1 < a → a < 1 →
      (orderParameter u v α β / (1 - a ^ 2) = 1 ↔
        Real.cos (α / 2) = 0 ∧ Real.cos (β / 2) = 0 ∧ axisDot u v ^ 2 < 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h := law i j hi hj Real.pi Real.pi
  change -1 < (1 / 2 : ℝ) → (1 / 2 : ℝ) < 1 → _ at h
  have ht := (h (by norm_num) (by norm_num)).2
    ⟨Real.cos_pi_div_two, Real.cos_pi_div_two, by norm_num [axisDot, i, j]⟩
  norm_num [orderParameter, areaFactor, axisDot, i, j, Real.sin_pi_div_two,
    rejected, realize] at ht

def source_registration : Registration arena (type_of% @phase_amplitude_eq_one_iff) where
  actual := areaReadout
  bridge := Iff.rfl
  variation := ⟨@phase_amplitude_eq_one_iff, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := area_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@phase_amplitude_eq_one_iff) (Realization areaSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.phase_amplitude_eq_one_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder.HalfTurns.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some areaReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
    definition := none
    coordinates := #[0, 1, 4]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "value"]
        stateBinder := 5
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HalfTurns

end

end Reg.D5.S3.Quantum.Dynamics.PulseControl.RepeatedTwoPulseOrder
