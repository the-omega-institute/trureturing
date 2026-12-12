import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source audit of the weighted Hessian comparison and recovery trial. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FiniteScaleWeightedComparison FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit AllPathWeakGap
open private anchor_radial_root from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison

private abbrev Sample := ℝ × ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Sample) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ sample =>
    let (c,m,g,eps,s,d) := sample
    lineHessian (normalizeCost 1 (eps*s) (eps*(1-s)) c) (m-g,m+g) d) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P := fun w => sInf (F w '' Ioi 0)
    let dMinus := (Real.sqrt 2/2,-(Real.sqrt 2/2))
    (∃ C ≥ 0, ∃ k > 0, ∃ eta > 0,
      ∀ {c m g eps s : ℝ}, c ∈ Ioo 0 1 → 0 < g → g < m → m+g ≤ 1 →
        0 ≤ eps → s ∈ Icc 0 1 → |c-rho|+1-(m-g) < eta →
        ∀ {d : ℝ × ℝ}, euclideanSquare d = 1 →
        let E := |c-rho|+1-(m-g)
        let z := min 1 (rho/c)
        let R := (m-rho/c)^2-(z-rho/c)^2
        let H := readH (c,m,g,eps,s,d)-diagonalCurvature c z
        H ≤ k/4 →
          (1-C*E)*(A*g^2+D*R+eps*b/g^3)+k/2*(d.1+d.2)^2 ≤ H) ∧
    ∃ y : ℝ → ℝ, (∀ w, 0 < y w ∧ F w (y w) = P w) ∧
      ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t →
        s ∈ Icc 0 1 → |c-rho|+t < eta →
        let W := (1-rho/c)/t
        let g := t*y W
        let m := 1-t*max W (y W)
        let z := min 1 (rho/c)
        0 < g ∧ g < m ∧ m+g ≤ 1 ∧
          readH (c,m,g,t^5,s,dMinus)-diagonalCurvature c z ≤
            (1+C*(|c-rho|+t))*t^2*P W

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,⟨hInterval,hRoot⟩,_⟩ := anchor_radial_root
  have hRho : rho ∈ Ioo 0 1 := ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
    hInterval.2.trans (by norm_num)⟩
  obtain ⟨C,hC,k,hK,eta,hEta,hEstimate⟩ := (law hRoot).1
  let g : ℝ := min (1/4) (min (eta/4) (1/(8*(C+1))))
  have hg : 0 < g := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hg₁ : g ≤ 1/4 := min_le_left _ _
  have hg₂ : g ≤ eta/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hg₃ : g ≤ 1/(8*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hMul := (le_div_iff₀ (show 0 < 8*(C+1) by positivity)).mp hg₃
  have hCE : 0 ≤ 1-C*(2*g) := by nlinarith only [hMul,hg]
  have hZero : min 1 (rho/rho) = 1 := by simp [hRho.1.ne']
  have hBase : 0 < diagonalCurvature rho 1 := by
    have hNum : 0 < 8-7*rho+6*rho^2 := by nlinarith [hRho.2,sq_nonneg rho]
    unfold diagonalCurvature
    simp only [mul_one,one_pow]
    exact div_pos hNum (mul_pos (by norm_num) (sub_pos.mpr hRho.2))
  have hNear : |rho-rho|+1-((1-g)-g) < eta := by
    rw [sub_self, abs_zero]
    linarith only [hg₂,hEta]
  have hLow : 0-diagonalCurvature rho (min 1 (rho/rho)) ≤ k/4 := by
    rw [hZero]
    linarith only [hBase,hK]
  have h := hEstimate (c := rho) (m := 1-g) (g := g) (eps := 0) (s := 0)
    hRho hg (by linarith only [hg₁]) (by linarith) (by norm_num) (by norm_num) hNear
    (d := (1,0)) (by norm_num [euclideanSquare]) hLow
  have hA : 0 < (30*rho^2-33*rho+36)/(1-rho) := by
    apply div_pos _ (sub_pos.mpr hRho.2)
    nlinarith only [sq_nonneg (rho-11/20)]
  have hD : 0 < rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2) := by
    have hh : 0 < 1-rho := sub_pos.mpr hRho.2
    apply div_pos (mul_pos hRho.1 _) (by positivity)
    nlinarith only [sq_nonneg (rho-53/72)]
  change (1-C*(|rho-rho|+1-((1-g)-g)))*
      ((30*rho^2-33*rho+36)/(1-rho)*g^2+
        rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)*
          (((1-g)-rho/rho)^2-(min 1 (rho/rho)-rho/rho)^2)+0*leadingGap rho 1/g^3)
      +k/2*((1:ℝ)+0)^2 ≤ 0-diagonalCurvature rho (min 1 (rho/rho)) at h
  have hTwo : |rho-rho|+1-((1-g)-g) = 2*g := by rw [sub_self,abs_zero]; ring
  rw [hTwo,hZero,div_self hRho.1.ne'] at h
  norm_num only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, mul_zero, zero_mul,
    zero_div, add_zero, one_pow, mul_one, zero_sub] at h
  have h₀ := mul_nonneg hCE (add_nonneg (mul_nonneg hA.le (sq_nonneg g))
    (mul_nonneg hD.le (sq_nonneg ((1-g)-1))))
  linarith only [h,h₀,hBase,hK]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  by_contra hn
  push Not at hn
  have hRead : actual.readout () () = zeroReadout.readout () () := by
    funext sample
    rcases sample with ⟨c,m,g,eps,s,d⟩
    refine (hn () (c,m,g,eps,s,d) (c,m,g,eps,s,(0,0))).trans ?_
    change lineHessian (normalizeCost 1 (eps*s) (eps*(1-s)) c) (m-g,m+g) (0,0) = 0
    have hConst : (fun r : ℝ =>
        normalizeCost 1 (eps*s) (eps*(1-s)) c (r • ((0,0) : ℝ × ℝ) + (m-g,m+g))) =
        fun _ => normalizeCost 1 (eps*s) (eps*(1-s)) c (m-g,m+g) := by simp
    unfold lineHessian
    rw [hConst]
    simp [iteratedDeriv_succ, deriv_const']
  have hActual : arena.Law actual := @finite_scale_weighted_comparison
  apply zero_rejected
  intro rho hRho
  simpa only [arena, ← hRead] using (hActual hRho)

noncomputable def weightedComparisonFamily :
    Registration arena (type_of% @finite_scale_weighted_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_weighted_comparison, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def weightedComparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_weighted_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison.finite_scale_weighted_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison.weightedComparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨weightedComparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison
