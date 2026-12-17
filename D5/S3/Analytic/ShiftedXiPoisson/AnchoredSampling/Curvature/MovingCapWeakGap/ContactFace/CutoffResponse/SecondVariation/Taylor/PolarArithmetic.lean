/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/PolarArithmetic
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: A small time-dependent radical correction preserves the quadratic separation series. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.PolarChart
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.PolarReadout

open Filter Asymptotics
open scoped Topology ContDiff

namespace NymanTaylor
noncomputable section

abbrev BiPolynomial := MvPolynomial (Fin 2) ℝ
abbrev BiSeries := MvPowerSeries (Fin 2) ℝ

def asPair (p : Fin 2 → ℝ) : ℝ × ℝ := (p 0,p 1)

private theorem asPair_coordinates (p : Fin 2 → ℝ) : twoCoordinates (asPair p) = p := by
  ext i
  fin_cases i <;> rfl

private theorem asPair_norm (p : Fin 2 → ℝ) : ‖asPair p‖ = ‖p‖ := by
  rw [← twoCoordinates_norm (asPair p),asPair_coordinates]

private theorem asPair_tendsto : Tendsto asPair (𝓝 0) (𝓝 0) := by
  have h : Continuous asPair := (continuous_apply 0).prodMk (continuous_apply 1)
  exact h.continuousAt.tendsto

private theorem truncate_polynomial_remainder (P : BiPolynomial) :
    (fun p => P.eval p-((P : BiSeries).truncTotal 3).eval p)
      =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := by
  have hTail : P-(P : BiSeries).truncTotal 3 ∈ MvPolynomial.idealOfVars (Fin 2) ℝ ^ 3 := by
    apply (MvPolynomial.mem_pow_idealOfVars_iff' ..).mpr
    intro m hm
    rw [MvPolynomial.coeff_sub,MvPowerSeries.coeff_truncTotal (P : BiSeries) hm,
      MvPolynomial.coeff_coe,sub_self]
  simpa only [map_sub] using eval_isLittleO_of_mem_pow_idealOfVars hTail

theorem BiPolynomial.hasTruncatedTaylor {f : (Fin 2 → ℝ) → ℝ} {P : BiPolynomial}
    (h : (fun p => f p-P.eval p) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ))) :
    HasTruncatedTaylor 2 f (P : BiSeries) := by
  unfold HasTruncatedTaylor
  refine (h.add (truncate_polynomial_remainder P)).congr_left fun p => ?_
  ring

theorem pair_remainder_to_series {f : ℝ × ℝ → ℝ} {P : BiPolynomial}
    (h : (fun p => f p-P.eval (twoCoordinates p)) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ))) :
    HasTruncatedTaylor 2 (f ∘ asPair) (P : BiSeries) := by
  apply BiPolynomial.hasTruncatedTaylor
  simpa only [Function.comp_def,asPair_coordinates,asPair_norm] using h.comp_tendsto asPair_tendsto

theorem pair_series_to_remainder {f : ℝ × ℝ → ℝ} {P : BiSeries}
    (h : HasTruncatedTaylor 2 (f ∘ asPair) P) :
    (fun p => f p-(P.truncTotal 3).eval (twoCoordinates p)) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := by
  have he (p : ℝ × ℝ) : asPair (twoCoordinates p) = p := rfl
  simpa only [Function.comp_def,he,twoCoordinates_norm] using h.comp_tendsto twoCoordinates_tendsto

theorem HasTruncatedTaylor.differentiableAt_two {f : (Fin 2 → ℝ) → ℝ} {P : BiSeries}
    (h : HasTruncatedTaylor 2 f P) : DifferentiableAt ℝ f 0 := by
  let q (p : Fin 2 → ℝ) := (P.truncTotal 3).eval p
  have hq : DifferentiableAt ℝ q 0 :=
    (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
      (P.truncTotal 3) 0 (Set.mem_univ _)).differentiableAt
  change (fun p => f p-q p) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) at h
  have hz := (h.def (c := 1) zero_lt_one).self_of_nhds
  have hVal : f 0 = q 0 := by simpa [sub_eq_zero] using hz
  have hSmall := h.trans (isLittleO_norm_pow_id (by decide : 1 < 2))
  have hDiffZero : HasFDerivAt (fun p => f p-q p) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) 0 := by
    apply HasFDerivAt.of_isLittleO
    simpa only [hVal,sub_self,zero_apply,sub_zero] using hSmall
  exact (hDiffZero.differentiableAt.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => (sub_add_cancel (f p) (q p)).symm)

theorem polar_radical_approximated_by_separation
    {g d c : (Fin 2 → ℝ) → ℝ} (hg : ContinuousAt g 0) (hd : ContinuousAt d 0)
    (hc : ContinuousAt c 0) (hg₀ : 0 < g 0) :
    let U (p : Fin 2 → ℝ) := √(g p^2+4*(p 0)^4*(d p)^2*(c p)^2)
    (fun p => U p-g p) =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := by
  intro U
  have hp : ContinuousAt (fun p : Fin 2 → ℝ => p 0) 0 := (continuous_apply 0).continuousAt
  have hU : ContinuousAt U 0 :=
    ((hg.pow 2).add (((hp.pow 4).const_mul 4).mul (hd.pow 2) |>.mul (hc.pow 2))).sqrt
  have hU₀ : U 0 = g 0 := by simp [U,Real.sqrt_sq hg₀.le]
  have hK : ContinuousAt (fun p => 4*(d p)^2*(c p)^2/(U p+g p)) 0 := by
    exact (((hd.pow 2).const_mul 4).mul (hc.pow 2)).div (hU.add hg) (by rw [hU₀]; positivity)
  have hBound := isBigO_const_of_tendsto hK.tendsto (one_ne_zero : (1 : ℝ) ≠ 0)
  have hT : (fun p : Fin 2 → ℝ => p 0) =O[𝓝 0] (fun p => ‖p‖) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).isBigO_id _ |>.norm_right
  have hT₄ := (hT.pow 4).trans_isLittleO (isLittleO_norm_pow_norm_pow (by decide : 2 < 4))
  have hSmall := hT₄.mul_isBigO hBound
  refine (hSmall.congr_right (by intro p; simp)).congr' ?_ .rfl
  filter_upwards [hg.eventually_const_lt hg₀] with p hp
  have hUpos : 0 < U p+g p := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hp
  rw [← mul_div_assoc]
  apply (div_eq_iff hUpos.ne').2
  have hSquare : U p^2 = g p^2+4*(p 0)^4*(d p)^2*(c p)^2 := by
    unfold U
    exact Real.sq_sqrt (by positivity)
  nlinarith only [hSquare]

theorem polar_radical_has_same_series
    {g d c : (Fin 2 → ℝ) → ℝ} {G : BiSeries}
    (hg : HasTruncatedTaylor 2 g G) (hd : ContinuousAt d 0)
    (hc : ContinuousAt c 0) (hg₀ : 0 < g 0) :
    HasTruncatedTaylor 2 (fun p => √(g p^2+4*(p 0)^4*(d p)^2*(c p)^2)) G := by
  have h := polar_radical_approximated_by_separation (HasTruncatedTaylor.differentiableAt_two hg).continuousAt hd hc hg₀
  unfold HasTruncatedTaylor at hg ⊢
  exact (h.add hg).congr_left fun p => sub_add_sub_cancel _ _ _


end
end NymanTaylor
