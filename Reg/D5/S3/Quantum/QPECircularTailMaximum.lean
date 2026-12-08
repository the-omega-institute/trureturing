import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.QPECircularTailMaximum
import Reg.Support.SingleDependentReadout

/-! Observe the circular tail as the phase varies at fixed grid size and radius. -/

namespace Reg.D5.S3.Quantum.QPECircularTailMaximum

open QuantumPhaseEstimationGeneral Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p θ => circularTail (p.1 + 1) θ p.2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) (θ ε s : ℝ), m < 2 ^ n →
    s ∈ Ioo (1 / 2) 1 → (↑(2 * 2 ^ n : ℕ) : ℝ) * ε = (m : ℝ) + s →
    let a := foldedOffset (2 * 2 ^ n) θ
    let L := evenGridFixedTail (2 ^ n) (2 * m + 1) (1 - s)
    let U := evenGridFixedTail (2 ^ n) (2 * m + 2) (1 / 2)
    R.readout () ⟨n, ε⟩ θ ≤ max L U ∧
      (R.readout () ⟨n, ε⟩ θ = max L U ↔
        (a = 1 - s ∧ U ≤ L) ∨ (a = 1 / 2 ∧ L ≤ U))

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => max (evenGridFixedTail 1 1 (1 / 4))
    (evenGridFixedTail 1 2 (1 / 2)) + 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 0 0 0 (3 / 8) (3 / 4)
    (by decide) (by constructor <;> norm_num) (by norm_num)).1
  change max (evenGridFixedTail 1 1 (1 / 4)) (evenGridFixedTail 1 2 (1 / 2)) + 1 ≤
    max (evenGridFixedTail 1 1 (1 - 3 / 4)) (evenGridFixedTail 1 2 (1 / 2)) at hb
  rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num] at hb
  exact (not_le_of_gt (lt_add_of_pos_right _ zero_lt_one)) hb

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨0, 3 / 8⟩, 0, 1 / 8, ?_⟩
  change circularTail 1 0 (3 / 8) ≠ circularTail 1 (1 / 8) (3 / 8)
  have h₀ : foldedOffset 2 0 = 0 := by simp [foldedOffset]
  have h₁ : foldedOffset 2 (1 / 8) = 1 / 4 := by
    have h : (2 : ℝ) * (1 / 8) = 1 / 4 := by norm_num
    rw [foldedOffset, Nat.cast_ofNat, h, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2]
    all_goals norm_num
  have hp : 0 < Real.sin (Real.pi * (1 / 4 / 2)) := by
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [circularTail_two, circularTail_two, h₀, h₁]
  norm_num at hp ⊢
  exact (pow_ne_zero 2 (ne_of_gt hp)).symm

def sourceRegistration :
    Registration arena (type_of% @circularTail_boundary_or_midpoint_maximum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@circularTail_boundary_or_midpoint_maximum, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@circularTail_boundary_or_midpoint_maximum) (Realization signature) Unit Unit := {
  unitName :=
    `QuantumPhaseEstimationGeneral.circularTail_boundary_or_midpoint_maximum.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QPECircularTailMaximum.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p θ => circularTail (p.1 + 1) θ p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QPECircularTailMaximum
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-! Observe the tail across radii on the full power-of-two grid family. -/

def endpointActual : Realization signature :=
  realize signature (fun _ p ε => circularTail p.1 p.2 ε) (fun e => nomatch e)

abbrev endpointArena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (θ ε : ℝ), 1 / 2 ≤ ε →
    R.readout () ⟨n, θ⟩ ε =
      if n = 0 ∧ ε = 1 / 2 ∧ foldedOffset 1 θ = 1 / 2 then 1 else 0

private def endpointRejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem endpoint_rejected_law : ¬ endpointArena.Law endpointRejected := by
  intro h
  have ha : foldedOffset 1 (1 / 2) = 1 / 2 := by
    rw [foldedOffset, Nat.cast_one, one_mul,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2]
    all_goals norm_num
  have he := h 0 (1 / 2) (1 / 2) le_rfl
  change (0 : ℝ) = if (0 : ℕ) = 0 ∧ (1 / 2 : ℝ) = 1 / 2 ∧
    foldedOffset 1 (1 / 2) = 1 / 2 then 1 else 0 at he
  rw [if_pos ⟨rfl, rfl, ha⟩] at he
  norm_num at he

private theorem endpoint_dependence : ObservationalDependence signature endpointActual := by
  intro i
  cases i
  refine ⟨⟨0, 1 / 2⟩, 1 / 2, 1, ?_⟩
  change circularTail 0 (1 / 2) (1 / 2) ≠ circularTail 0 (1 / 2) 1
  have ha : foldedOffset 1 (1 / 2) = 1 / 2 := by
    rw [foldedOffset, Nat.cast_one, one_mul,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2]
    all_goals norm_num
  rw [circularTail_large_radius 0 (1 / 2) (1 / 2) le_rfl,
    circularTail_large_radius 0 (1 / 2) 1 (by norm_num)]
  norm_num [ha]

def endpointSourceRegistration :
    Registration endpointArena (type_of% @circularTail_large_radius) where
  actual := endpointActual
  bridge := Iff.rfl
  variation := ⟨@circularTail_large_radius, endpointRejected, endpoint_rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    endpointArena.Law endpointActual endpointRejected endpoint_rejected_law
  dependence := endpoint_dependence

def endpointRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@circularTail_large_radius) (Realization signature) Unit Unit := {
  unitName := `QuantumPhaseEstimationGeneral.circularTail_large_radius.__information_unit
  realizationName := `Reg.D5.S3.Quantum.QPECircularTailMaximum.endpointSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨endpointArena⟩
  objectArena := .source ⟨endpointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source endpointArena ⟨endpointSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p ε => circularTail p.1 p.2 ε)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QPECircularTailMaximum
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Quantum.QPECircularTailMaximum
