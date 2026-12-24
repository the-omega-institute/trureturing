/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/GapQuotient
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Second-order contact distance and extended gap ratio on a transverse ray. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.StationaryProfile
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.ContactRemainder
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity

open Filter Asymptotics
open scoped Topology ContDiff Nat Interval
open Finsupp MvPowerSeries
open Polynomial
namespace NymanTaylor

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactCurve
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.TimeEnergy
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio
open private contact_gap_eq_derivative_average from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity

noncomputable section

def twoCoordinates (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1,p.2]

theorem twoCoordinates_norm (p : ℝ × ℝ) : ‖twoCoordinates p‖ = ‖p‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
    intro i
    fin_cases i
    · exact norm_fst_le p
    · exact norm_snd_le p
  · rw [Prod.norm_def, max_le_iff]
    exact ⟨norm_le_pi_norm (twoCoordinates p) 0,norm_le_pi_norm (twoCoordinates p) 1⟩

theorem twoCoordinates_tendsto : Tendsto twoCoordinates (𝓝 (0 : ℝ × ℝ)) (𝓝 0) := by
  have hCont : Continuous twoCoordinates := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hZero : twoCoordinates (0 : ℝ × ℝ) = 0 := by ext i; fin_cases i <;> rfl
  simpa only [hZero] using (hCont.continuousAt (x := 0)).tendsto

def centeredGap (x : ℝ × ℝ → ℝ × ℝ) (k : ℝ) (z : ℝ × ℝ) : ℝ :=
  (x (z.1,k+z.2)).2-(x (z.1,k+z.2)).1

def gapSeries (rho k : ℝ) : MvPowerSeries (Fin 2) ℝ :=
  let s := stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3
  s 1-s 0

def gapCoefficientAt (rho k : ℝ) (i j : ℕ) : ℝ :=
  (gapSeries rho k).coeff (exponent i j)

private theorem cubic_gap_raw {rho k : ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt x (0,k)) (hX₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    (fun z => centeredGap x k z - ((gapSeries rho k).truncTotal 4).eval (twoCoordinates z))
      =o[𝓝 0] (fun z => ‖z‖^(3 : ℕ)) := by
  have h := (actual_stationary_series hRoot hk hX hX₀ hStat).comp_tendsto twoCoordinates_tendsto
  let v (p : ℝ × ℝ) := x (p.1,k+p.2)
  let q (p : ℝ × ℝ) (i : Fin 2) :=
    ((stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3 i).truncTotal 4).eval
      (twoCoordinates p)
  have hr : (fun z => v z-(k+q z 0,k+q z 1)) =o[𝓝 0] (fun z => ‖z‖^(3 : ℕ)) := by
    have h0 (z : ℝ × ℝ) : twoCoordinates z 0 = z.1 := rfl
    have h1 (z : ℝ × ℝ) : twoCoordinates z 1 = z.2 := rfl
    simpa only [Function.comp_def, twoCoordinates_norm, v, q, h0, h1] using h
  have h₁ : (fun z : ℝ × ℝ => (v z).1-(k+q z 0)) =o[𝓝 0] (fun z => ‖z‖^(3 : ℕ)) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hr.def hε] with z hz
    exact (norm_fst_le (v z-(k+q z 0,k+q z 1))).trans hz
  have h₂ : (fun z : ℝ × ℝ => (v z).2-(k+q z 1)) =o[𝓝 0] (fun z => ‖z‖^(3 : ℕ)) := by
    apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [hr.def hε] with z hz
    exact (norm_snd_le (v z-(k+q z 0,k+q z 1))).trans hz
  refine (h₂.sub h₁).congr_left fun z => ?_
  simp only [centeredGap, gapSeries, map_sub, v, q]
  ring

private theorem pure_cap_coefficients {a : ℕ → ℕ → ℝ}
    {G : ℝ × ℝ → ℝ}
    (h : (fun z => G z-(cubicPolynomial a).eval (twoCoordinates z))
      =o[𝓝 0] (fun z => ‖z‖ ^ (3:ℕ)))
    (hLine : (fun w : ℝ => G (0,w)) =ᶠ[𝓝 0] id) :
    a 0 0 = 0 ∧ a 0 1 = 1 ∧ a 0 2 = 0 ∧ a 0 3 = 0 := by
  let p : ℝ[X] := Polynomial.C (a 0 0)+Polynomial.monomial 1 (a 0 1)+
    Polynomial.monomial 2 (a 0 2)+Polynomial.monomial 3 (a 0 3)
  have hCont : Tendsto (fun w : ℝ => ((0:ℝ),w)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hEval (w : ℝ) : (cubicPolynomial a).eval (twoCoordinates (0,w)) = p.eval w := by
    rw [cubicPolynomial_eval]
    simp [twoCoordinates,p,Polynomial.eval_monomial]
  have hNorm (w : ℝ) : ‖((0:ℝ),w)‖ = ‖w‖ := by simp [Prod.norm_def]
  have hR : (fun w => w-p.eval w) =o[𝓝 0] (fun w => w^3) := by
    have hR₁ : (fun w : ℝ => G (0,w)-(cubicPolynomial a).eval (twoCoordinates (0,w)))
        =o[𝓝 0] (fun w => ‖w^3‖) := by
      simpa only [Function.comp_def, hNorm, norm_pow] using h.comp_tendsto hCont
    exact (hR₁.congr' (hLine.mono fun w hw => by
      change G (0,w)-(cubicPolynomial a).eval (twoCoordinates (0,w)) = w-p.eval w
      change G (0,w) = w at hw
      rw [hw, hEval]) .rfl).of_norm_right
  have hCoeffs := polynomial_coefficients_match (p := Polynomial.X) (q := p) (n := 3)
    (by simpa only [Polynomial.eval_X] using hR)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [p, Polynomial.coeff_C, Polynomial.coeff_monomial] using (hCoeffs 0 (by decide)).symm
  · simpa [p, Polynomial.coeff_C, Polynomial.coeff_monomial] using (hCoeffs 1 (by decide)).symm
  · simpa [p, Polynomial.coeff_C, Polynomial.coeff_monomial, Polynomial.coeff_X] using (hCoeffs 2 (by decide)).symm
  · simpa [p, Polynomial.coeff_C, Polynomial.coeff_monomial, Polynomial.coeff_X] using (hCoeffs 3 (by decide)).symm

theorem actual_centered_gap_cubic {rho k : ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt x (0,k)) (hX₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0) :
    let a := gapCoefficientAt rho k
    (fun z : ℝ × ℝ => centeredGap x k z -
      (a 1 0*z.1+z.2+a 2 0*z.1^2+a 1 1*z.1*z.2+
        a 3 0*z.1^3+a 2 1*z.1^2*z.2+a 1 2*z.1*z.2^2)) =o[𝓝 0] (fun z => ‖z‖^3) := by
  intro a
  have h := cubic_gap_raw hRoot hk hX hX₀ hStat
  rw [truncTotal_four_eq_cubic] at h
  change (fun z => centeredGap x k z-(cubicPolynomial a).eval (twoCoordinates z)) =o[𝓝 0] _ at h
  have hNear : Tendsto (fun w : ℝ => k+w) (𝓝 0) (𝓝 k) := by
    have h : Continuous (fun w : ℝ => k+w) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto
  have hLine : (fun w : ℝ => centeredGap x k (0,w)) =ᶠ[𝓝 0] id := by
    filter_upwards [hNear.eventually (stationary_contact_germ hRoot hk hX₀ hX hStat).2] with w hw
    change (x (0,k+w)).2-(x (0,k+w)).1 = w
    rw [hw]
    ring
  obtain ⟨h00,h01,h02,h03⟩ := pure_cap_coefficients h hLine
  simpa [cubicPolynomial_eval, twoCoordinates, h00,h01,h02,h03] using h


theorem actual_contact_quotient_taylor
    {rho k s slope : ℝ} {W : ℝ → ℝ} {x : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt x (0,k)) (hX₀ : x (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,x p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (x (t,W t)).2 = (x (t,W t)).1) :
    let a := gapCoefficientAt rho k
    let Δ (p : ℝ × ℝ) := (x p).2-(x p).1
    let d (t : ℝ) := k+slope*t-W t
    let τ (t : ℝ) := ∫ u in (0:ℝ)..1, fderiv ℝ Δ (t,W t+u*d t) (0,1)
    (fun t : ℝ => d t-((slope-s)*t+(a 2 0+s*a 1 1)*t^2)) =o[𝓝 0] (fun t => t^2) ∧
      (fun t : ℝ => τ t-(1+a 1 1*t+(a 2 1+(slope+s)*a 1 2)*t^2)) =o[𝓝 0] (fun t => t^2) := by
  intro a Δ d τ
  let W0 (t : ℝ) := W t-k
  have hW0 : HasDerivAt W0 s 0 := hW.sub_const k
  have hW00 : W0 0 = 0 := by simp [W0,hW₀]
  have hGZero : ∀ᶠ t in 𝓝 0, centeredGap x k (t,W0 t) = 0 := by
    filter_upwards [hContact] with t ht
    have he : k + W0 t = W t := by unfold W0; ring
    simpa only [centeredGap,he] using sub_eq_zero.mpr ht
  have hPoly := actual_centered_gap_cubic hRoot hk hX hX₀ hStat
  have hD := (contact_curve_quadratic_remainder hW0 hW00 hGZero hPoly).2
  refine ⟨hD.neg_left.congr_left (by intro t; unfold W0 d; ring), ?_⟩
  have hX₂ := (stationary_contact_germ hRoot hk hX₀ hX hStat).1
  have hΔ : ContDiffAt ℝ 2 Δ (0,k) := hX₂.snd.sub hX₂.fst
  let e : ℝ × ℝ := (0,1)
  let C (w : ℝ) : ℝ × ℝ := (0,k+w)
  have hC : HasDerivAt C e 0 :=
    (hasDerivAt_const 0 (0:ℝ)).prodMk ((hasDerivAt_id 0).const_add k)
  have hC₀ : C 0 = (0,k) := by simp [C]
  have hNearW : Tendsto (fun w : ℝ => k+w) (𝓝 0) (𝓝 k) := by
    have h : Continuous (fun w : ℝ => k+w) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto
  have hIdentity : (Δ ∘ C) =ᶠ[𝓝 0] id := by
    filter_upwards [hNearW.eventually (stationary_contact_germ hRoot hk hX₀ hX hStat).2] with w hw
    simp [Δ,C,hw]
  have hDeriv := ((hC₀.symm ▸ hΔ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hC
  rw [hC₀] at hDeriv
  have hAt : fderiv ℝ Δ (0,k) e = 1 :=
    hDeriv.unique ((hasDerivAt_id 0).congr_of_eventuallyEq hIdentity)
  have hτ₀ : τ 0 = 1 := by simp [τ,d,hW₀,show fderiv ℝ Δ (0,k) (0,1) = 1 from hAt]
  have hΔZero : ∀ᶠ t in 𝓝 0, Δ (t,W t) = 0 := hContact.mono fun _ ht => sub_eq_zero.mpr ht
  have hQuotient := contact_gap_eq_derivative_average hΔ hW.continuousAt hW₀ hΔZero
  let path (t : ℝ) := (t,k+slope*t)
  have hPath : Tendsto path (𝓝 0) (𝓝 (0,k)) := by
    have h : Continuous path := by unfold path; fun_prop
    simpa [path] using (h.continuousAt (x := 0)).tendsto
  have hRatio : ∀ᶠ t in 𝓝 0, slope*t-W0 t ≠ 0 →
      centeredGap x k (t,slope*t) = (slope*t-W0 t)*τ t := by
    filter_upwards [hPath.eventually hQuotient] with t ht hn
    have he : slope*t-W0 t = d t := by unfold W0 d; ring
    rw [he] at hn ⊢
    have hh := ht (sub_ne_zero.mp hn)
    have hValue : Δ (path t) / d t = τ t := by
      simpa [path,d,τ,Prod.smul_def,smul_eq_mul,mul_assoc] using hh
    change Δ (path t) = _
    rw [(div_eq_iff hn).mp hValue, mul_comm]
  exact contact_quotient_quadratic_remainder hW0 hW00 hSlope hτ₀ hGZero hRatio hPoly


end
end NymanTaylor
