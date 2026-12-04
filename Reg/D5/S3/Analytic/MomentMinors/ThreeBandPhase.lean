import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.MomentMinors.ThreeBandPhase
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the spectral determinant readouts. -/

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

private def threeProbes (i : Fin 3) : ℝ := i.val

private theorem threeProbes_ordered : StrictMono threeProbes := by
  intro i j h
  change (i.val : ℝ) < (j.val : ℝ)
  exact_mod_cast h

private theorem threeProbes_span : threeProbes (Fin.last 2) - threeProbes 0 < (5 / 2 : ℝ) := by
  norm_num [threeProbes]

private theorem pointProfile_even : Function.Even pointProfile := by
  intro x
  simp [pointProfile]

private abbrev orderedArena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {H : ℝ → ℝ} {w L amp φ ψ : ℝ},
    2 ≤ N → (N : ℝ) * w ≤ L →
    (∀ s, w ≤ |s| → H s = 0) → Function.Even H →
    ∀ (u : Fin (N + 1) → ℝ), StrictMono u → u (Fin.last N) - u 0 < L →
    (Matrix.of fun i j => r.readout () () H L amp φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L amp ψ (u j - u i)).det =
      2 * (-1 : ℂ)^N * (amp : ℂ) * ((Real.cos φ : ℂ) - (Real.cos ψ : ℂ)) *
        ∏ i, (H (circularGap L u i) : ℂ)

private theorem orderedRejected : ¬ orderedArena.Law rejected := by
  intro h
  have h' := @h 2 pointProfile 1 (5 / 2) 0 0 0 (by norm_num) (by norm_num)
    pointProfile_zero pointProfile_even
    threeProbes threeProbes_ordered threeProbes_span
  simp only [rejected, realize] at h'
  change (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)).det -
      (Matrix.of fun i j : Fin 3 =>
        kernel pointProfile (5 / 2) 0 0 (threeProbes j - threeProbes i)).det = _ at h'
  rw [Matrix.det_fin_three, Matrix.det_fin_three] at h'
  norm_num [Matrix.of_apply, threeProbes, kernel, pointProfile] at h'

def orderedSource : Registration orderedArena (type_of% @det_sub_ordered) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_sub_ordered, rejected, orderedRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    orderedArena.Law actual rejected orderedRejected
  dependence := dependence

def orderedRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_sub_ordered) (Realization signature) Unit Unit where
  unitName := `ThreeBandPhase.ordered.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase.orderedSource
  realizationSource := none
  generated := false
  arena := .source ⟨orderedArena⟩
  objectArena := .source ⟨orderedArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source orderedArena ⟨orderedSource⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg",
        "body", "body", "fn", "fn", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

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

private abbrev optimumArena : Arena where
  signature := signature
  Law readout := ∀ {N : ℕ} {H : ℝ → ℝ} {w L r φ ψ : ℝ},
    2 ≤ N → (N : ℝ) * w ≤ L → L < (N + 1 : ℝ) * w → 0 < r →
    (∀ s, w ≤ |s| → H s = 0) → Function.Even H →
    (∀ s ∈ Set.Ioo 0 w, 0 < H s) → ConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H) →
    ∀ (u : Fin (N + 1) → ℝ), StrictMono u → u (Fin.last N) - u 0 < L →
    let d := L / (N + 1 : ℝ)
    let contrast := ‖(Matrix.of fun i j => readout.readout () () H L r φ (u j - u i)).det -
      (Matrix.of fun i j => kernel H L r ψ (u j - u i)).det‖
    let bound := (2 * r * |Real.cos φ - Real.cos ψ|) * H d ^ (N + 1)
    contrast ≤ bound ∧
      (StrictConcaveOn ℝ (Set.Ioo 0 w) (Real.log ∘ H) → Real.cos φ ≠ Real.cos ψ →
        (contrast = bound ↔ ∀ i, circularGap L u i = d))

private theorem optimumRejected : ¬ optimumArena.Law rejected := by
  intro h
  have h' := @h 2 boxProfile 1 (5 / 2) (1 / 2) 0 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    boxProfile_zero boxProfile_even boxProfile_pos boxProfile_log_concave
    threeProbes threeProbes_ordered threeProbes_span
  have hb := h'.1
  simp only [rejected, realize] at hb
  change ‖(Matrix.of fun _ _ : Fin 3 => (0 : ℂ)).det -
      (Matrix.of fun i j : Fin 3 =>
        kernel boxProfile (5 / 2) (1 / 2) 0 (threeProbes j - threeProbes i)).det‖ ≤ _ at hb
  rw [Matrix.det_fin_three, Matrix.det_fin_three] at hb
  norm_num [Matrix.of_apply, threeProbes, kernel, boxProfile] at hb

def optimumSource : Registration optimumArena (type_of% @det_sub_ordered_norm_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@det_sub_ordered_norm_le, rejected, optimumRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    optimumArena.Law actual rejected optimumRejected
  dependence := dependence

def optimumRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@det_sub_ordered_norm_le) (Realization signature) Unit Unit where
  unitName := `ThreeBandPhase.optimum.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase.optimumSource
  realizationSource := none
  generated := false
  arena := .source ⟨optimumArena⟩
  objectArena := .source ⟨optimumArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source optimumArena ⟨optimumSource⟩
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
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "value",
        "arg", "fn", "arg", "arg", "arg", "body", "body", "fn", "fn", "fn",
        "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev rotationSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℝ)
    (fun p => Fin (p.1 + 1) → ℝ) (fun p => Fin (p.1 + 1) → ℝ)

private def rotationActual : Realization rotationSignature :=
  realize rotationSignature (fun _ p u => circularGap p.2 u) (fun e => nomatch e)

private def rotationRejected : Realization rotationSignature :=
  realize rotationSignature (fun _ _ _ _ => 3) (fun e => nomatch e)

private abbrev rotationArena : Arena where
  signature := rotationSignature
  Law R := ∀ {N : ℕ} {L w : ℝ}, 0 < N → (N : ℝ) * w ≤ L →
    ∀ {u : Fin (N + 1) → ℝ}, Monotone u → u (Fin.last N) - u 0 < L →
    ∀ (σ : Equiv.Perm (Fin (N + 1))) (B : Fin (N + 1) → ℤ),
    (∀ i, -1 ≤ B i ∧ B i ≤ 1) → (∑ i, B i) = 1 →
    (∀ i, |u i - u (σ i) - L * (B i : ℝ)| < w) →
    σ = finRotate (N + 1) ∧ ∀ i, R.readout () ⟨N, L⟩ u i < w

private def twoProbes (i : Fin 2) : ℝ := i.val

private theorem rotationRejected_law : ¬ rotationArena.Law rotationRejected := by
  let B : Fin 2 → ℤ := fun i => i.val
  have hmono : Monotone twoProbes := by
    intro i j h
    change (i.val : ℝ) ≤ (j.val : ℝ)
    exact_mod_cast h
  have hspan : twoProbes (Fin.last 1) - twoProbes 0 < (2 : ℝ) := by norm_num [twoProbes]
  have hb : ∀ i, -1 ≤ B i ∧ B i ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [B]
  have hsum : ∑ i, B i = 1 := by norm_num [Fin.sum_univ_two, B]
  have hr : ∀ i : Fin 2, |twoProbes i - twoProbes (finRotate 2 i) - 2 * (B i : ℝ)| < 3 / 2 := by
    intro i
    have h₀ : (finRotate 2) 0 = 1 := by decide
    have h₁ : (finRotate 2) 1 = 0 := by decide
    fin_cases i <;> norm_num [twoProbes, B, h₀, h₁]
  intro h
  have hf := (@h 1 2 (3 / 2) (by decide) (by norm_num) twoProbes hmono hspan
    (finRotate 2) B hb hsum hr).2 0
  change (3 : ℝ) < 3 / 2 at hf
  norm_num at hf

private theorem rotationDependence : ObservationalDependence rotationSignature rotationActual := by
  intro _
  refine ⟨⟨1, 2⟩, fun _ => 0, twoProbes, ?_⟩
  intro h
  have hc := congrFun h 0
  change circularGap 2 (fun _ : Fin 2 => 0) 0 = circularGap 2 twoProbes 0 at hc
  have h₀ : (finRotate 2) 0 = 1 := by decide
  have hlast : (0 : Fin 2) ≠ Fin.last 1 := by decide
  norm_num [circularGap, twoProbes, h₀, hlast] at hc

def rotationSource : Registration rotationArena (type_of% @positive_winding_forces_rotation) where
  actual := rotationActual
  bridge := Iff.rfl
  variation := ⟨@positive_winding_forces_rotation, rotationRejected, rotationRejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity rotationArena.Law
    rotationActual rotationRejected rotationRejected_law
  dependence := rotationDependence

def rotationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@positive_winding_forces_rotation) (Realization rotationSignature) Unit Unit where
  unitName := `ThreeBandPhase.rotation.audit
  realizationName := `Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase.rotationSource
  realizationSource := none
  generated := false
  arena := .source ⟨rotationArena⟩
  objectArena := .source ⟨rotationArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source rotationArena ⟨rotationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rotationSignature (fun _ p u => circularGap p.2 u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.ThreeBandPhase
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.ThreeBandPhase
