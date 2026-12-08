import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
import Reg.Support.SingleDependentReadout

/-! Source-bound audits for the cycloidal radius and time readouts. -/

noncomputable section

open LeanInformationAudit Real Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open OmegaMath.ExponentialRadialCoordinates
open OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision

namespace Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision

private abbrev signature (P : Type) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature P (fun _ => ℝ) (fun _ => ℝ)

private def family {P : Type} (law : Realization (signature P) → Prop)
    {statement : Prop} (statementProof : statement)
    (observe : P → ℝ → ℝ)
    (bridge : statement ↔ law (realize (signature P) (fun _ => observe) (fun e => nomatch e)))
    (reject : P → ℝ → ℝ)
    (rejected : ¬ law (realize (signature P) (fun _ => reject) (fun e => nomatch e)))
    (depends : ∃ p x y, observe p x ≠ observe p y) :
    Registration ⟨signature P, law⟩ statement where
  actual := realize (signature P) (fun _ => observe) (fun e => nomatch e)
  bridge := bridge
  variation := ⟨bridge.mp statementProof, _, rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity law _ _ rejected
  dependence _ := depends

private theorem time_endpoints : remainingTime 0 = 0 ∧ remainingTime 1 = 1 := by
  simp [remainingTime, pi_ne_zero]

private theorem normalized_endpoints :
    normalizedProfile 0 = RadialKeplerCollision.coefficient 0 ∧ normalizedProfile 1 = 1 := by
  simp [normalizedProfile, time_endpoints.2]

private theorem coefficient_zero_lt_one : RadialKeplerCollision.coefficient 0 < 1 := by
  have hp := (normalizedTail_spec 0).2
  have h := hp.1 (show (0 : ℝ) ∈ Icc 0 1 by simp) (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one
  simpa [hp.2.1, hp.2.2.1, truncation] using h

private theorem time_dependence : remainingTime 0 ≠ remainingTime 1 := by
  simp [time_endpoints.1, time_endpoints.2]

private theorem profile_dependence : normalizedProfile 0 ≠ normalizedProfile 1 := by
  simpa [normalized_endpoints.1, normalized_endpoints.2] using coefficient_zero_lt_one.ne

private def modelReadout (M η : ℝ) : ℝ :=
  (cycloidalTime M π - cycloidalTime M η) / cycloidalTime M π

private abbrev modelArena : Arena where
  signature := signature ℝ
  Law R := ∀ {M η : ℝ}, 0 < M → η ∈ Icc 0 π →
    let ρ := cycloidalRadius M η / (2 * M)
    ρ ∈ Icc 0 1 ∧ R.readout () M η = remainingTime ρ

def modelFamily : Registration modelArena (type_of% @cycloidal_remainingTime) :=
  family modelArena.Law @cycloidal_remainingTime modelReadout Iff.rfl (fun _ _ => 2)
    (by
      intro h
      have e := (h (M := 1) (η := 0) (by norm_num) (by simp [pi_pos.le])).2
      norm_num [realize, cycloidalRadius, time_endpoints.2] at e)
    (by
      refine ⟨1, 0, π, ?_⟩
      simp [modelReadout, (cycloidal_endpoints 1).2.2.1, (cycloidal_endpoints 1).2.2.2, pi_ne_zero])

private abbrev seriesArena : Arena where
  signature := signature Unit
  Law R := ∀ {ρ : ℝ}, ρ ∈ Icc 0 1 →
    Summable (fun n : ℕ => ‖RadialKeplerCollision.coefficient n * ρ ^ n‖) ∧
      HasSum (fun n : ℕ => RadialKeplerCollision.coefficient n * ρ ^ n) (R.readout () () ρ)

def seriesFamily : Registration seriesArena (type_of% @normalizedProfile_hasSum) :=
  family seriesArena.Law @normalizedProfile_hasSum (fun _ => normalizedProfile) Iff.rfl
    (fun _ _ => 0)
    (by
      intro h
      have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
      have e := (normalizedProfile_hasSum h1).2.unique (h h1).2
      norm_num [realize, normalized_endpoints.2] at e)
    ⟨(), 0, 1, profile_dependence⟩

private abbrev tailArena : Arena where
  signature := signature ℕ
  Law R := ∀ (N : ℕ),
    ContinuousOn (normalizedTail N) (Icc 0 1) ∧
      StrictMonoOn (normalizedTail N) (Icc 0 1) ∧
      normalizedTail N 0 = RadialKeplerCollision.coefficient N ∧
      normalizedTail N 1 = 1 - truncation N 1 ∧
      ∀ ρ ∈ Ioc (0 : ℝ) 1,
        R.readout () N ρ = (normalizedProfile ρ - truncation N ρ) / ρ ^ N

def tailFamily : Registration tailArena (type_of% normalizedTail_spec) :=
  family tailArena.Law normalizedTail_spec normalizedTail Iff.rfl (fun _ _ => 0)
    (by
      intro h
      have e := (h 0).2.2.2.2 1 (by simp)
      norm_num [realize, truncation, normalized_endpoints.2] at e)
    (by
      have h := (normalizedTail_spec 0).2.1
      exact ⟨0, 0, 1, (h (by simp) (by simp) zero_lt_one).ne⟩)

private abbrev sharpArena : Arena where
  signature := signature Unit
  Law R := ∀ (N : ℕ) (L U : ℝ),
    (∀ ρ ∈ Icc (0 : ℝ) 1,
      L * ρ ^ N ≤ R.readout () () ρ - truncation N ρ ∧
      R.readout () () ρ - truncation N ρ ≤ U * ρ ^ N) ↔
        L ≤ RadialKeplerCollision.coefficient N ∧ 1 - truncation N 1 ≤ U

def sharpFamily : Registration sharpArena (type_of% sharp_remainder_bounds) :=
  family sharpArena.Law sharp_remainder_bounds (fun _ => normalizedProfile) Iff.rfl
    (fun _ _ => 0)
    (by
      intro h
      have e := ((h 0 0 0).mp (by simp [realize, truncation])).2
      norm_num [truncation] at e)
    ⟨(), 0, 1, profile_dependence⟩

private abbrev boundsArena : Arena where
  signature := signature Unit
  Law R := ∀ {ρ : ℝ}, ρ ∈ Icc 0 1 →
    (4 / (3 * π)) * (ρ * sqrt ρ) ≤ remainingTime ρ ∧
      R.readout () () ρ ≤ ρ * sqrt ρ

def boundsFamily : Registration boundsArena (type_of% @remainingTime_bounds) :=
  family boundsArena.Law @remainingTime_bounds (fun _ => remainingTime) Iff.rfl (fun _ _ => 2)
    (by
      intro h
      have e := (h (show (1 : ℝ) ∈ Icc 0 1 by simp)).2
      norm_num [realize] at e)
    ⟨(), 0, 1, time_dependence⟩

def modelRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cycloidal_remainingTime) (Realization (signature ℝ)) Type Unit where
  unitName := `OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision.cycloidal_remainingTime.__information_unit
  realizationName := `Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision.modelFamily
  realizationSource := none
  generated := false
  arena := .source ⟨modelArena⟩
  objectArena := .source ⟨modelArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source modelArena ⟨modelFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℝ) (fun _ => modelReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def seriesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normalizedProfile_hasSum) (Realization (signature Unit)) Type Unit where
  unitName := `OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision.normalizedProfile_hasSum.__information_unit
  realizationName := `Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision.seriesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨seriesArena⟩
  objectArena := .source ⟨seriesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seriesArena ⟨seriesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit) (fun _ _ => normalizedProfile) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def tailRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (normalizedTail_spec) (Realization (signature ℕ)) Type Unit where
  unitName := `OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision.normalizedTail_spec.__information_unit
  realizationName := `Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision.tailFamily
  realizationSource := none
  generated := false
  arena := .source ⟨tailArena⟩
  objectArena := .source ⟨tailArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source tailArena ⟨tailFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature ℕ) (fun _ => normalizedTail) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "arg", "arg", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sharpRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (sharp_remainder_bounds) (Realization (signature Unit)) Type Unit where
  unitName := `OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision.sharp_remainder_bounds.__information_unit
  realizationName := `Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision.sharpFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit) (fun _ _ => normalizedProfile) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def boundsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@remainingTime_bounds) (Realization (signature Unit)) Type Unit where
  unitName := `OmegaMath.ExponentialRadialCoordinates.RadialKeplerCollision.remainingTime_bounds.__information_unit
  realizationName := `Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision.boundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundsArena⟩
  objectArena := .source ⟨boundsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundsArena ⟨boundsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit) (fun _ _ => remainingTime) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℝ
  sourceSelection := some {
    owner := `D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analysis.ExponentialRadialCoordinates.RadialKeplerCollision
