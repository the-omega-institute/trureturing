/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/FaceChart
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The centered face chart has an explicit quadratic Taylor polynomial. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.RayChart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.FaceLevel

open Filter Asymptotics Polynomial
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactProfile
open MovingCapWeakGap.ContactBranchDisagreementVolume
open MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData

namespace NymanTaylor
noncomputable section

private theorem affine_line_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} (x e : V) (hf : ContDiffAt ℝ 2 f x) :
    let g (s : ℝ) := f (x+s • e)
    deriv g 0 = fderiv ℝ f x e ∧
      iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ f) x e e := by
  intro g
  let line (s : ℝ) := x+s • e
  have hline : ContDiffAt ℝ 2 line 0 := by unfold line; fun_prop
  have hzero : line 0 = x := by simp [line]
  have hD (s : ℝ) : HasDerivAt line e s := by
    simpa [line] using ((hasDerivAt_id s).smul_const e).const_add x
  have hDf : deriv line = fun _ => e := funext fun s => (hD s).deriv
  have hD₂ : iteratedDeriv 2 line 0 = 0 := by
    rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hDf, deriv_const]
  change deriv (f ∘ line) 0 = _ ∧ iteratedDeriv 2 (f ∘ line) 0 = _
  have h := (hzero.symm ▸ hf).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
  constructor
  · simpa only [hzero] using (h.hasFDerivAt.comp_hasDerivAt 0 (hD 0)).deriv
  · rw [iteratedDeriv_vcomp_two (hzero.symm ▸ hf) hline, hzero, hDf, hD₂, map_zero, add_zero]
    rw [iteratedFDeriv_two_apply]


noncomputable def quadraticForm (a00 a10 a01 a20 a11 a02 : ℝ) (x : ℝ × ℝ) : ℝ :=
  a00+a10*x.1+a01*x.2+a20*x.1^2+a11*x.1*x.2+a02*x.2^2

theorem quadratic_line_derivative_match {F : ℝ × ℝ → ℝ}
    {a00 a10 a01 a20 a11 a02 : ℝ} (v : ℝ × ℝ) (hF : ContDiffAt ℝ 2 F 0)
    (h : (fun x => F x-quadraticForm a00 a10 a01 a20 a11 a02 x) =o[𝓝 0] (fun x => ‖x‖^2)) :
    F 0 = a00 ∧ fderiv ℝ F 0 v = a10*v.1+a01*v.2 ∧
      fderiv ℝ (fderiv ℝ F) 0 v v = 2*(a20*v.1^2+a11*v.1*v.2+a02*v.2^2) := by
  let P := quadraticForm a00 a10 a01 a20 a11 a02
  let c1 := a10*v.1+a01*v.2
  let c2 := a20*v.1^2+a11*v.1*v.2+a02*v.2^2
  let p : ℝ[X] := Polynomial.C a00 + Polynomial.monomial 1 c1 + Polynomial.monomial 2 c2
  let R (t : ℝ) := F (t • v)
  have hPath : ContDiffAt ℝ 2 (fun t : ℝ => t • v) 0 := by fun_prop
  have hCont : ContDiffAt ℝ 2 R 0 :=
    (show ContDiffAt ℝ 2 F ((0:ℝ) • v) by simpa using hF).comp 0 hPath
  have hNear : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using hPath.continuousAt.tendsto
  have hNorm : (fun t : ℝ => ‖t • v‖ ^ (2:ℕ)) =O[𝓝 0] (fun t => t ^ (2:ℕ)) := by
    refine isBigO_iff.2 ⟨‖v‖^2, .of_forall fun t => ?_⟩
    rw [norm_pow, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      norm_pow,mul_pow,mul_comm]
  have hEval (t : ℝ) : p.eval t = P (t • v) := by
    simp [p,c1,c2,P,quadraticForm,smul_eq_mul,Polynomial.eval_monomial]
    ring
  have hR : (fun t => R t-p.eval t) =o[𝓝 0] (fun t => t^2) := by
    simpa only [Function.comp_def, hEval, R] using (h.comp_tendsto hNear).trans_isBigO hNorm
  have h₀ := coeff_eq_iteratedDeriv_of_remainder (n := 2) (k := 0) hCont (by decide) hR
  have h₁ := coeff_eq_iteratedDeriv_of_remainder (n := 2) (k := 1) hCont (by decide) hR
  have h₂ := coeff_eq_iteratedDeriv_of_remainder (n := 2) (k := 2) hCont (by decide) hR
  have hDeriv := affine_line_derivatives (0 : ℝ × ℝ) v hF
  have hF₀ : F 0 = a00 := by
    simpa [p,Polynomial.coeff_C,Polynomial.coeff_monomial,R] using h₀.symm
  have hF₁ : fderiv ℝ F 0 v = c1 := by
    rw [← hDeriv.1]
    simpa [p,Polynomial.coeff_C,Polynomial.coeff_monomial,R] using h₁.symm
  have hF₂ : fderiv ℝ (fderiv ℝ F) 0 v v = 2*c2 := by
    rw [← hDeriv.2]
    have hh : c2 = (1/2:ℝ)*iteratedDeriv 2 R 0 := by
      norm_num [p,Polynomial.coeff_C,Polynomial.coeff_monomial,Nat.factorial] at h₂ ⊢
      exact h₂
    simp only [R, zero_add] at hh ⊢
    linarith
  exact ⟨hF₀,hF₁,hF₂⟩

theorem stationary_value_quadratic_remainder {F : ℝ × ℝ → ℝ}
    {z : ℝ → ℝ} {s a00 a10 a01 a20 a11 a02 : ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (hz : HasDerivAt z s 0) (hz₀ : z 0 = 0)
    (hStat : ∀ᶠ t in 𝓝 0, fderiv ℝ F (t,z t) (0,1) = 0)
    (hCoeff : (fun p => F p-quadraticForm a00 a10 a01 a20 a11 a02 p)
      =o[𝓝 0] (fun p => ‖p‖^2))
    (hDouble : a02 ≠ 0) :
    a01 = 0 ∧ s = -a11/(2*a02) ∧
      (fun t => F (t,z t)-(a00+a10*t+(a20-a11^2/(4*a02))*t^2))
        =o[𝓝 0] (fun t => t^2) := by
  let e₁ : ℝ × ℝ := (1,0)
  let e₂ : ℝ × ℝ := (0,1)
  let H := fderiv ℝ (fderiv ℝ F) 0
  have hDiag₁ : H e₁ e₁ = 2*a20 := by
    simpa [H,e₁] using (quadratic_line_derivative_match e₁ hF hCoeff).2.2
  have hDiag₂ : H e₂ e₂ = 2*a02 := by
    simpa [H,e₂] using (quadratic_line_derivative_match e₂ hF hCoeff).2.2
  have hDiagSum : H (e₁+e₂) (e₁+e₂) = 2*(a20+a11+a02) := by
    simpa [H,e₁,e₂] using (quadratic_line_derivative_match (e₁+e₂) hF hCoeff).2.2
  have hSymm : H e₂ e₁ = H e₁ e₂ :=
    (hF.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq e₂ e₁
  have hMix : H e₁ e₂ = a11 := by
    simp only [map_add,add_apply] at hDiagSum
    linarith only [hDiag₁,hDiag₂,hDiagSum,hSymm]
  have hLinear₂ : fderiv ℝ F 0 e₂ = a01 := by
    simpa [e₂] using (quadratic_line_derivative_match e₂ hF hCoeff).2.1
  have ha₀ : a01 = 0 := by
    have h := hStat.self_of_nhds
    change fderiv ℝ F (0,z 0) e₂ = 0 at h
    rw [hz₀] at h
    exact hLinear₂.symm.trans h
  let line (t : ℝ) := (t,z t)
  have hLine : HasDerivAt line (1,s) 0 := (hasDerivAt_id 0).prodMk hz
  have hLine₀ : line 0 = 0 := by simp [line,hz₀]
  let eval := ContinuousLinearMap.apply ℝ ℝ e₂
  have hHF : HasFDerivAt (fderiv ℝ F) H (line 0) := by
    rw [hLine₀]
    exact ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hDerivative : HasDerivAt (fun t => fderiv ℝ F (line t) e₂) (H (1,s) e₂) 0 :=
    (eval.hasFDerivAt.comp (line 0) hHF).comp_hasDerivAt 0 hLine
  have hDerivZero : H (1,s) e₂ = 0 :=
    hDerivative.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq hStat)
  have hSplit : (1,s) = e₁+s • e₂ := by simp [e₁,e₂]
  rw [hSplit,map_add,map_smul,add_apply,smul_apply,
    smul_eq_mul,hMix,hDiag₂] at hDerivZero
  have hs : s = -a11/(2*a02) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hDouble)).2
    linarith only [hDerivZero]
  refine ⟨ha₀,hs,?_⟩
  have hR := compose_remainder_at_linear_scale hCoeff hz hz₀
  have hzLin : (fun t => z t-s*t) =o[𝓝 0] (fun t => t) := by
    simpa [hz₀,smul_eq_mul,mul_comm s] using hz.isLittleO
  have hZbig : z =O[𝓝 0] (fun t : ℝ => t) := by simpa [hz₀] using hz.isBigO_sub
  have htbig : (fun t : ℝ => t) =O[𝓝 0] (fun t => t) := isBigO_refl _ _
  have hzSum : (fun t => z t+s*t) =O[𝓝 0] (fun t : ℝ => t) :=
    hZbig.add (htbig.const_mul_left s)
  have hCross : (fun t => a11*t*(z t-s*t)) =o[𝓝 0] (fun t => t^2) := by
    simpa [pow_two,mul_assoc] using (htbig.mul_isLittleO hzLin).const_mul_left a11
  have hSquare : (fun t => a02*(z t-s*t)*(z t+s*t)) =o[𝓝 0] (fun t => t^2) := by
    simpa [pow_two,mul_assoc] using (hzLin.mul_isBigO hzSum).const_mul_left a02
  have hA : a20+a11*s+a02*s^2 = a20-a11^2/(4*a02) := by
    rw [hs]
    field_simp
    ring
  refine ((hR.add hCross).add hSquare).congr_left fun t => ?_
  rw [← hA]
  simp only [quadraticForm,ha₀,zero_mul,add_zero]
  ring


def faceCenter (rho : ℝ) : ℝ :=
  radialCoefficient rho rho 1/(5*anchorScaleCoefficient rho 1+radialCoefficient rho rho 1)

def rayEnergyPolynomial (rho k s slope : ℝ) (base direction ratioFactor : ℝ × ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  let E := spatialExpression rho k base
  let P := MvPowerSeries.pderiv 6 (MvPowerSeries.pderiv 6 E.1.series)
  spatialAveragePolynomial 6 1 (-1) (P.truncTotal 3)
    (rayChartPolynomial rho k s slope direction ratioFactor)

def facePolynomial (rho k s slope : ℝ) : MvPolynomial (Fin 2) ℝ :=
  rayEnergyPolynomial rho k s slope (faceCenter rho,faceCenter rho-1) (1,1) (0,-1)

def rayRatio (k slope : ℝ) (W : ℝ → ℝ) (branch : ℝ × ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, fderiv ℝ (fun p => (branch p).2-(branch p).1)
    (t,W t+u*(k+slope*t-W t)) (0,1)

def centeredFace (rho k slope : ℝ) (W : ℝ → ℝ) (branch : ℝ × ℝ → ℝ × ℝ)
    (tz : ℝ × ℝ) : ℝ :=
  let p := (tz.1,k+slope*tz.1)
  let a := faceCenter rho+tz.2
  energyAverage rho ((p.1,p.2,branch p),p.2-W p.1,(a,a-rayRatio k slope W branch tz.1))

private theorem face_chartInput (rho k slope : ℝ) (W : ℝ → ℝ)
    (branch : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    chartInput k (faceCenter rho,faceCenter rho-1)
      (rayChartCoordinates k slope W branch (1,1) (0,-1) (twoCoordinates p)) =
      ((p.1,k+slope*p.1,branch (p.1,k+slope*p.1)),k+slope*p.1-W p.1,
      (faceCenter rho+p.2,faceCenter rho+p.2-rayRatio k slope W branch p.1)) := by
  simp [chartInput, displacedDirection, rayChartCoordinates, twoCoordinates, rayRatio]
  all_goals ring

theorem actual_face_polynomial_remainder
    {rho k s slope : ℝ} {W : ℝ → ℝ} {branch : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hX : ContinuousAt branch (0,k)) (hX₀ : branch (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,branch p) = 0)
    (hW : HasDerivAt W s 0) (hW₀ : W 0 = k) (hSlope : slope ≠ s)
    (hContact : ∀ᶠ t in 𝓝 0, (branch (t,W t)).2 = (branch (t,W t)).1) :
    (fun p => centeredFace rho k slope W branch p-(facePolynomial rho k s slope).eval (twoCoordinates p))
      =o[𝓝 0] (fun p => ‖p‖^(2:ℕ)) := by
  have h := (actual_ray_chart_taylor hRoot hk hX hX₀ hStat hW hW₀ hSlope hContact
    (faceCenter rho,faceCenter rho-1) (1,1) (0,-1)).1
  simpa only [Function.comp_def,twoCoordinates_norm,face_chartInput,centeredFace,facePolynomial,
    rayEnergyPolynomial] using h.comp_tendsto twoCoordinates_tendsto

private theorem exponent_zero (i j : ℕ) : exponent i j 0 = i := by simp [exponent]
private theorem exponent_one (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent, show (1 : Fin 2) ≠ 0 by decide]
private theorem exponent_degree (i j : ℕ) : (exponent i j).degree = i+j := by
  simp [exponent,Finsupp.degree_single]
private theorem exponent_eq {i j u v : ℕ} : exponent i j = exponent u v ↔ i = u ∧ j = v := by
  constructor
  · intro h
    exact ⟨by simpa [exponent_zero] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) h,
      by simpa [exponent_one] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem polynomial_quadratic_eval (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    ((P : MvPowerSeries (Fin 2) ℝ).truncTotal 3).eval (twoCoordinates z) =
      quadraticForm (P.coeff (exponent 0 0)) (P.coeff (exponent 1 0)) (P.coeff (exponent 0 1))
        (P.coeff (exponent 2 0)) (P.coeff (exponent 1 1)) (P.coeff (exponent 0 2)) z := by
  let a (i j : ℕ) := if i+j < 3 then P.coeff (exponent i j) else 0
  have hp : (P : MvPowerSeries (Fin 2) ℝ).truncTotal 3 = cubicPolynomial a := by
    ext m
    have hm : exponent (m 0) (m 1) = m := by
      ext i
      fin_cases i
      · exact exponent_zero ..
      · exact exponent_one ..
    let x := m 0
    let y := m 1
    change exponent x y = m at hm
    rw [← hm,MvPowerSeries.coeff_truncTotal_eq_ite,exponent_degree,MvPolynomial.coeff_coe]
    by_cases h : x+y < 3
    · have hx : x < 3 := by omega
      have hy : y < 3 := by omega
      interval_cases x <;> interval_cases y <;>
        first | (exfalso; omega) | norm_num [cubicPolynomial, MvPolynomial.coeff_monomial, exponent_eq,a]
    · have hd {i j : ℕ} (hs : i+j < 3) : ¬ (i=x ∧ j=y) := by
        rintro ⟨rfl,rfl⟩
        exact h hs
      simp [cubicPolynomial,MvPolynomial.coeff_monomial,exponent_eq,a,h,hd (by decide : 0+0<3),
        hd (by decide : 1+0<3),hd (by decide : 0+1<3),hd (by decide : 2+0<3),
        hd (by decide : 1+1<3),hd (by decide : 0+2<3)]
  rw [hp,cubicPolynomial_eval]
  norm_num [a,twoCoordinates,quadraticForm]

theorem polynomial_remainder_to_quadratic {F : ℝ × ℝ → ℝ}
    {P : MvPolynomial (Fin 2) ℝ}
    (h : (fun z => F z-P.eval (twoCoordinates z)) =o[𝓝 0] (fun z => ‖z‖^(2:ℕ))) :
    let a (i j : ℕ) := P.coeff (exponent i j)
    (fun z => F z-quadraticForm (a 0 0) (a 1 0) (a 0 1) (a 2 0) (a 1 1) (a 0 2) z)
      =o[𝓝 0] (fun z => ‖z‖^(2:ℕ)) := by
  intro a
  let Q := (P : MvPowerSeries (Fin 2) ℝ).truncTotal 3
  have hTail : P-Q ∈ MvPolynomial.idealOfVars (Fin 2) ℝ ^ 3 := by
    apply (MvPolynomial.mem_pow_idealOfVars_iff' ..).mpr
    intro m hm
    simp only [Q,MvPolynomial.coeff_sub,MvPowerSeries.coeff_truncTotal (P : MvPowerSeries (Fin 2) ℝ) hm,MvPolynomial.coeff_coe,sub_self]
  have hSmall := (eval_isLittleO_of_mem_pow_idealOfVars (n := 2) hTail).comp_tendsto
    twoCoordinates_tendsto
  simp only [Function.comp_def,map_sub,twoCoordinates_norm] at hSmall
  refine (h.add hSmall).congr_left fun z => ?_
  rw [show Q.eval (twoCoordinates z) = _ from polynomial_quadratic_eval P z]
  ring


end
end NymanTaylor
