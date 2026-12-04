import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.ThreeBandPhase
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the two spectral determinant readouts. -/

namespace Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandPhase

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ)
    (fun _ => ℝ → ℝ → ℝ → ℝ → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ H => kernel H) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), fun _ => 0, fun _ => 1, ?_⟩
  intro he
  have h := congrFun (congrFun (congrFun (congrFun he 0) 0) 0) 0
  change kernel (fun _ => 0) 0 0 0 0 = kernel (fun _ => 1) 0 0 0 0 at h
  simp [kernel] at h

private def pointProfile (x : ℝ) : ℝ := if x = 0 then 1 else 0

private theorem pointProfile_zero (x : ℝ) (h : 1 ≤ |x|) : pointProfile x = 0 := by
  have hx : x ≠ 0 := by
    intro h'
    norm_num [h'] at h
  simp [pointProfile, hx]

private abbrev lowerArena : Arena where
  signature := signature
  Law r := ∀ {H : ℝ → ℝ} {w L amp φ ψ : ℝ} {n : ℕ},
    (n : ℝ) * w ≤ L → (∀ x, w ≤ |x| → H x = 0) → ∀ u : Fin n → ℝ,
    (Matrix.of fun i j => r.readout () () H L amp φ (u j - u i)).det =
      (Matrix.of fun i j => kernel H L amp ψ (u j - u i)).det

private theorem lowerRejected : ¬ lowerArena.Law rejected := by
  intro h
  have h' := @h pointProfile 1 2 0 0 0 1 (by norm_num)
    pointProfile_zero (fun _ => 0)
  simp [rejected, realize, Matrix.det_unique, kernel, pointProfile] at h'

def lowerSource : Registration lowerArena (type_of% @det_eq_of_order_mul_width_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_eq_of_order_mul_width_le, rejected, lowerRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    lowerArena.Law actual rejected lowerRejected
  dependence := dependence

def lowerRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_eq_of_order_mul_width_le) (Realization signature) Unit Unit where
  unitName := `ThreeBandPhase.lower.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase.lowerSource
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena⟩
  objectArena := .source ⟨lowerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source lowerArena ⟨lowerSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => kernel H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.ThreeBandPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "body", "body", "fn", "fn",
        "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev upperArena : Arena where
  signature := signature
  Law r := ∀ {H : ℝ → ℝ} {w amp d φ ψ : ℝ} {N : ℕ},
    2 ≤ N → 0 < d → w ≤ 2 * d → (∀ x, w ≤ |x| → H x = 0) →
    let L := (N + 1 : ℝ) * d
    (Matrix.of fun i j : Fin (N + 1) =>
      r.readout () () H L amp φ (((j.val : ℝ) - i.val) * d)).det -
      (Matrix.of fun i j : Fin (N + 1) =>
        kernel H L amp ψ (((j.val : ℝ) - i.val) * d)).det =
      (-1 : ℂ)^N * (amp : ℂ) *
        ((H (-d) : ℂ)^(N + 1) *
          (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I)) +
        (H d : ℂ)^(N + 1) *
          (Complex.exp (-(φ : ℂ) * Complex.I) - Complex.exp (-(ψ : ℂ) * Complex.I)))

private theorem upperRejected : ¬ upperArena.Law rejected := by
  intro h
  have h' := @h pointProfile 1 0 1 0 0 3 (by norm_num) (by norm_num)
    (by norm_num) pointProfile_zero
  simp only [rejected, realize] at h'
  have hmatrix : (Matrix.of fun i j : Fin 4 =>
      kernel pointProfile ((((3 : ℕ) : ℝ) + 1) * 1) 0 0 (((j.val : ℝ) - i.val) * 1)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Matrix.of_apply, kernel, pointProfile]
  have hzero : (Matrix.of fun _ _ : Fin 4 => (0 : ℂ)) = 0 := by
    ext i j
    rfl
  rw [hzero, hmatrix, Matrix.det_one] at h'
  norm_num [Matrix.det_zero] at h'

def upperSource : Registration upperArena (type_of% @det_sub_equispaced) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_sub_equispaced, rejected, upperRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    upperArena.Law actual rejected upperRejected
  dependence := dependence

def upperRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_sub_equispaced) (Realization signature) Unit Unit where
  unitName := `ThreeBandPhase.upper.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase.upperSource
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena⟩
  objectArena := .source ⟨upperArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source upperArena ⟨upperSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => kernel H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.ThreeBandPhase
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg",
        "body", "body", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase
