import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the spectral determinant readouts. -/

namespace Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandPhase
open _root_.D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts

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

private def threeProbes (i : Fin 3) : ℝ := i.val

private def boxProfile (x : ℝ) : ℝ := if |x| < 1 then 1 else 0

private theorem boxProfile_zero (x : ℝ) (hx : 1 ≤ |x|) : boxProfile x = 0 := by
  simp [boxProfile, not_lt_of_ge hx]

private theorem boxProfile_even : Function.Even boxProfile := by
  intro x
  simp [boxProfile]

private theorem boxProfile_pos (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : 0 < boxProfile x := by
  simp [boxProfile, abs_of_pos hx.1, hx.2]

private theorem boxProfile_log_concave : ConcaveOn ℝ (Set.Ioo 0 1) (Real.log ∘ boxProfile) := by
  apply (concaveOn_const (0 : ℝ) (convex_Ioo (0 : ℝ) 1)).congr
  intro x hx
  simp [boxProfile, abs_of_pos hx.1, hx.2]

private abbrev sharpArena : Arena where
  signature := signature
  Law readout := ∀ {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ},
    2 ≤ N → (N : ℝ) * w ≤ L → L < (N + 1 : ℝ) * w → 0 ≤ r →
    (∀ s, w ≤ |s| → H s = 0) → Function.Even H →
    (∀ s ∈ Set.Ioo 0 w, 0 < H s) → ConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H) →
    let d := L / (N + 1 : ℝ)
    let contrast := fun u : Fin (N + 1) → ℝ =>
      ‖(Matrix.of fun i j => readout.readout () () H L r φ (u j - u i)).det -
        (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det‖
    let bound := (2 * max r (r ^ (2 * (N / 2) + 1)) * |Real.cos φ - Real.cos ψ|) *
      H d ^ (N + 1)
    (∀ u, contrast u ≤ bound) ∧
      (r ≤ 1 → contrast (fun i => (i.val : ℝ) * d) = bound) ∧
      (1 ≤ r → contrast (fun i => (i.val : ℝ) * d - L * ((i.val % 2 : ℕ) : ℝ)) = bound)

private theorem sharpRejected : ¬ sharpArena.Law rejected := by
  intro h
  have h' := @h 2 boxProfile 1 (5 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) boxProfile_zero boxProfile_even boxProfile_pos
    boxProfile_log_concave
  have hb := h'.1 threeProbes
  simp only [rejected, realize] at hb
  change ‖(Matrix.of fun _ _ : Fin 3 => (0 : ℂ)).det -
      (Matrix.of fun i j : Fin 3 =>
        kernel boxProfile (5 / 2) (1 / 2) 0 (threeProbes j - threeProbes i)).det‖ ≤ _ at hb
  rw [Matrix.det_fin_three, Matrix.det_fin_three] at hb
  norm_num [Matrix.of_apply, threeProbes, kernel, boxProfile] at hb

def sharpSource : Registration sharpArena (type_of% @det_sub_global_sharp) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_sub_global_sharp, rejected, sharpRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    sharpArena.Law actual rejected sharpRejected
  dependence := dependence

def sharpRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_sub_global_sharp) (Realization signature) Unit Unit where
  unitName := `ThreeBandProbeLifts.sharp.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts.sharpSource
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => kernel H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "value", "body", "arg", "fn",
        "arg", "arg", "arg", "body", "body", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.ThreeBandProbeLifts
