import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source audit of the mixed inner and outer Hessian readout near collision. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FiniteScaleGapComparison FixedCapWeakGap WeightedCappedLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison

private abbrev Sample := ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Sample) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ sample =>
    let (c,u,v,share,d) := sample
    share * lineHessian (normalizeCost 0 1 0 c) (u,v) d +
      (1-share) * lineHessian (normalizeCost 0 0 1 c) (u,v) d) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readGap := model.readout () ()
    ∀ {rho : ℝ}, rho ∈ Ioo 0 1 →
    ∃ C ≥ 0, ∃ eta > 0,
      ∀ {c u v share : ℝ}, c ∈ Ioo 0 1 → 0 < u → u < v → v ≤ 1 →
        share ∈ Icc 0 1 → |c-rho|+1-u < eta →
        ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
          |(halfGap (u,v))^3 * readGap (c,u,v,share,d) -
            leadingGap rho 1 * (1-(d.1+d.2)^2/2)| ≤ C*(|c-rho|+1-u)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  have hCap : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨C,hC,eta,hEta,hEstimate⟩ := law hCap
  let eps : ℝ := min (1/4) (min (eta/2) (1/(2*(C+1))))
  have hEpos : 0 < eps := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hEupper : eps ≤ 1/4 := min_le_left _ _
  have hEeta : eps ≤ eta/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hEsmall : eps ≤ 1/(2*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hMul := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp hEsmall
  let a : ℝ := Real.sqrt 2 / 2
  have hSquare : a^2 = 1/2 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hUnit : euclideanSquare (a,-a) = 1 := by
    unfold euclideanSquare
    dsimp
    nlinarith only [hSquare]
  have hBound := hEstimate (c := 1/2) (u := 1-eps) (v := 1) (share := 0)
    hCap (by linarith) (by linarith) le_rfl (by norm_num) (by
      rw [sub_self, abs_zero]
      linarith) (a,-a) hUnit
  change |(halfGap (1-eps,1))^3 * 0 -
    leadingGap (1/2) 1 * (1-(a + -a)^2/2)| ≤ C*(|(1/2 : ℝ)-1/2|+1-(1-eps)) at hBound
  norm_num [leadingGap, abs_of_nonneg] at hBound
  nlinarith only [hBound,hMul,hEpos]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  by_contra hn
  push Not at hn
  have hRead : actual.readout () () = zeroReadout.readout () () := by
    funext sample
    rcases sample with ⟨c,u,v,share,d⟩
    refine (hn () (c,u,v,share,d) (c,u,v,share,(0,0))).trans ?_
    change share * lineHessian (normalizeCost 0 1 0 c) (u,v) (0,0) +
      (1-share) * lineHessian (normalizeCost 0 0 1 c) (u,v) (0,0) = 0
    have hZero (F : ℝ × ℝ → ℝ) : lineHessian F (u,v) (0,0) = 0 := by
      have hConst : (fun r : ℝ => F (r • ((0,0) : ℝ × ℝ) + (u,v))) = fun _ => F (u,v) := by
        simp
      unfold lineHessian
      rw [hConst]
      simp [iteratedDeriv_succ, deriv_const']
    rw [hZero,hZero,mul_zero,mul_zero,add_zero]
  have hActual : arena.Law actual := @finite_scale_gap_comparison
  apply zero_rejected
  intro rho hRho
  simpa only [arena, ← hRead] using (hActual hRho)

noncomputable def gapComparisonFamily :
    Registration arena (type_of% @finite_scale_gap_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_gap_comparison, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def gapComparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_gap_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison.finite_scale_gap_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison.gapComparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨gapComparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison
