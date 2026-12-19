/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/NodeArithmetic
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Second-order series arithmetic for the polar cutoff and amplitude. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.PolarArithmetic

open Filter Asymptotics
open scoped Topology

namespace NymanTaylor
noncomputable section

local notation "C" => MvPowerSeries.C
local notation "X" => MvPowerSeries.X

theorem time_square_mul_has_series {A : (Fin 2 → ℝ) → ℝ}
    (hA : ContinuousAt A 0) :
    HasTruncatedTaylor 2 (fun p => (p 0)^2*A p) (C (A 0)*X 0^2) := by
  have hT := (HasTruncatedTaylor.coord (ι := Fin 2) 2 (by decide) 0).pow
    (continuous_apply 0).continuousAt 2
  have hPoly := (HasTruncatedTaylor.const (ι := Fin 2) 2 (A 0)).mul hT continuousAt_const
  have hErr : (fun p => A p-A 0) =o[𝓝 0] (fun _ => (1:ℝ)) :=
    (isLittleO_one_iff _).2 (by simpa using hA.tendsto.sub (tendsto_const_nhds (x := A 0)))
  have hTbig : (fun p : Fin 2 → ℝ => p 0) =O[𝓝 0] (fun p => ‖p‖) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).isBigO_id _ |>.norm_right
  have hProd := ((hTbig.pow 2).mul_isLittleO hErr).congr_right fun p => by rw [mul_one]
  unfold HasTruncatedTaylor at hPoly ⊢
  exact (hProd.add hPoly).congr_left fun p => by ring

def polarCutoffSeries (A B : BiSeries) (c₀ g₀ β : ℝ) : BiSeries :=
  A - C (c₀^2/g₀*(1-β^2))*X 0^2 - B

theorem polar_cutoff_has_series
    {a b c d g : (Fin 2 → ℝ) → ℝ} {A B : BiSeries}
    (ha : HasTruncatedTaylor 2 a A) (hb : HasTruncatedTaylor 2 b B)
    (hc : ContinuousAt c 0) (hd : ContinuousAt d 0) (hg : ContinuousAt g 0)
    (hg₀ : 0 < g 0) (β : ℝ) :
    let U (p : Fin 2 → ℝ) := √(g p^2+4*(p 0)^4*(d p)^2*(c p)^2)
    HasTruncatedTaylor 2
      (fun p => a p-(p 0)^2*(2*(c p)^2/(U p+g p))*(1-β^2)-b p)
      (polarCutoffSeries A B (c 0) (g 0) β) := by
  intro U
  let K (p : Fin 2 → ℝ) := (2*(c p)^2/(U p+g p))*(1-β^2)
  have hp : ContinuousAt (fun p : Fin 2 → ℝ => p 0) 0 := (continuous_apply 0).continuousAt
  have hU : ContinuousAt U 0 :=
    ((hg.pow 2).add (((hp.pow 4).const_mul 4).mul (hd.pow 2) |>.mul (hc.pow 2))).sqrt
  have hU₀ : U 0 = g 0 := by simp [U,Real.sqrt_sq hg₀.le]
  have hK : ContinuousAt K 0 :=
    (((hc.pow 2).const_mul 2).div (hU.add hg) (by change U 0+g 0 ≠ 0; rw [hU₀]; positivity)).mul_const _
  have hK₀ : K 0 = (c 0)^2/(g 0)*(1-β^2) := by
    unfold K
    rw [hU₀]
    field_simp [hg₀.ne']
    ring
  have hTerm := time_square_mul_has_series hK
  rw [hK₀] at hTerm
  exact ((ha.sub hTerm).sub hb).congr (.of_forall fun p => by unfold K; ring)

def polarWeightSeries (Cjet G : BiSeries) (g₀ r scale : ℝ) : BiSeries :=
  C scale*(C r+X 1)^2*Cjet*(C g₀⁻¹*normalizedBinomial g₀ (-1) G)

theorem polar_weight_has_series
    {c d g : (Fin 2 → ℝ) → ℝ} {Cjet G : BiSeries}
    (hc : HasTruncatedTaylor 2 c Cjet) (hd : ContinuousAt d 0)
    (hg : HasTruncatedTaylor 2 g G) (hg₀ : 0 < g 0) (r scale : ℝ) :
    let U (p : Fin 2 → ℝ) := √(g p^2+4*(p 0)^4*(d p)^2*(c p)^2)
    HasTruncatedTaylor 2 (fun p => scale*(r+p 1)^2*c p/U p)
      (polarWeightSeries Cjet G (g 0) r scale) := by
  intro U
  have hc' := HasTruncatedTaylor.differentiableAt_two hc
  have hU : HasTruncatedTaylor 2 U G := polar_radical_has_same_series hg hd hc'.continuousAt hg₀
  have hU' := HasTruncatedTaylor.differentiableAt_two hU
  have hU₀ : U 0 = g 0 := by simp [U,Real.sqrt_sq hg₀.le]
  have hInv := hU.inv hU' (by decide) (hU₀.symm ▸ hg₀.ne')
  rw [hU₀] at hInv
  have hCoord := (HasTruncatedTaylor.const (ι := Fin 2) 2 r).add
    (HasTruncatedTaylor.coord (ι := Fin 2) 2 (by decide) 1)
  have hR : ContinuousAt (fun p : Fin 2 → ℝ => r+p 1) 0 :=
    continuousAt_const.add (continuous_apply 1).continuousAt
  have hP := (HasTruncatedTaylor.const (ι := Fin 2) 2 scale).mul
    (hCoord.pow hR 2) continuousAt_const
  have hPCont : ContinuousAt (fun p : Fin 2 → ℝ => scale*(r+p 1)^2) 0 :=
    (hR.pow 2).const_mul _
  exact ((hP.mul hc hPCont).mul hInv (hPCont.mul hc'.continuousAt)).congr
    (.of_forall fun _ => (div_eq_mul_inv _ _).symm)


end
end NymanTaylor
