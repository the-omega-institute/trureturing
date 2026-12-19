/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/ScalarProfile
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Exact scalar formulas for the regularized profile and its rotated data. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Gap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreementVolume
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactCurve
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.SmoothData
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature.DerivativeCalculus
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.UpperFaceMinimum
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.ContactRatio
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.GapRegularity
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open scoped ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

private theorem second_deriv_product {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun t => f t*g t) 0 =
      f 0*iteratedDeriv 2 g 0+2*deriv f 0*deriv g 0+iteratedDeriv 2 f 0*g 0 := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [iteratedDeriv_zero,iteratedDeriv_one]

theorem linear_factor_quotient_jets {N : ℝ → ℝ} (hN : ContDiffAt ℝ 2 N 0)
    {f₁ f₂ f₃ f₄ : ℝ} (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) (h₃ : f₃ ≠ 0)
    (h₄ : f₄ ≠ 0) (s₁ s₂ s₃ s₄ : ℝ) :
    let D (t : ℝ) := (f₁+s₁*t)*(f₂+s₂*t)*(f₃+s₃*t)*(f₄+s₄*t)
    let h := s₁/f₁+s₂/f₂+s₃/f₃+s₄/f₄
    let q := (s₁/f₁)^2+(s₂/f₂)^2+(s₃/f₃)^2+(s₄/f₄)^2
    deriv (fun t => N t/D t) 0 = (deriv N 0-N 0*h)/D 0 ∧
      iteratedDeriv 2 (fun t => N t/D t) 0 =
        (iteratedDeriv 2 N 0-2*deriv N 0*h+N 0*(h^2+q))/D 0 := by
  intro D h q
  let A (f s t : ℝ) := f+s*t
  have hA (f s : ℝ) : ContDiffAt ℝ 2 (A f s) 0 := by unfold A; fun_prop
  have hA₀ (f s : ℝ) : A f s 0 = f := by simp [A]
  have hA' (f s t : ℝ) : HasDerivAt (A f s) s t := by
    simpa [A] using ((hasDerivAt_id t).const_mul s).const_add f
  have hA₁ (f s : ℝ) : deriv (A f s) 0 = s := (hA' f s 0).deriv
  have hA₂ (f s : ℝ) : iteratedDeriv 2 (A f s) 0 = 0 := by
    have hh : deriv (A f s) = fun _ => s := funext fun t => (hA' f s t).deriv
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hh]
    simp
  have hD : ContDiffAt ℝ 2 D 0 := by unfold D; fun_prop
  have hD₀ : D 0 = f₁*f₂*f₃*f₄ := by simp [D]
  have hDne : D 0 ≠ 0 := by rw [hD₀]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄
  let a := A f₁ s₁
  let b := A f₂ s₂
  let c := A f₃ s₃
  let d := A f₄ s₄
  have ha : ContDiffAt ℝ 2 a 0 := hA f₁ s₁
  have hb : ContDiffAt ℝ 2 b 0 := hA f₂ s₂
  have hc : ContDiffAt ℝ 2 c 0 := hA f₃ s₃
  have hd : ContDiffAt ℝ 2 d 0 := hA f₄ s₄
  have derive_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
      deriv (fun t => f t*g t) 0 = deriv f 0*g 0+f 0*deriv g 0 :=
    deriv_fun_mul (hf.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))
  have hD₁ : deriv D 0 = D 0*h := by
    change deriv (fun t => a t*b t*c t*d t) 0 = _
    rw [derive_mul ((ha.mul hb).mul hc) hd,derive_mul (ha.mul hb) hc,derive_mul ha hb]
    dsimp only [a,b,c,d,h,D]
    simp only [hA₀,hA₁,mul_zero,add_zero]
    field_simp [h₁,h₂,h₃,h₄]
  have hD₂ : iteratedDeriv 2 D 0 = D 0*(h^2-q) := by
    change iteratedDeriv 2 (fun t => a t*b t*c t*d t) 0 = _
    rw [second_deriv_product ((ha.mul hb).mul hc) hd,
      second_deriv_product (ha.mul hb) hc, second_deriv_product ha hb,
      derive_mul (ha.mul hb) hc,derive_mul ha hb]
    dsimp only [a,b,c,d,h,q,D]
    simp only [hA₀,hA₁,hA₂,mul_zero,add_zero,zero_mul,zero_add]
    field_simp [h₁,h₂,h₃,h₄]
    ring
  constructor
  · change deriv (N/D) 0 = _
    rw [((hN.differentiableAt (by norm_num)).hasDerivAt.div
      (hD.differentiableAt (by norm_num)).hasDerivAt hDne).deriv,hD₁]
    field_simp [hDne]
  · rw [second_derivative_div_at_zero hN hD hDne,hD₁,hD₂]
    field_simp [hDne]
    ring


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

theorem outer_residue_directional_jets
    {c x y : ℝ} (hy : y ≠ 0) (hcy : 2-c*y ≠ 0) (hcxy : 2-c*x-c*y ≠ 0) (a b : ℝ) :
    let G := outerResidue c
    let D := y*y*(2-c*y)*(2-c*x-c*y)
    let N := (1-c*x)^2+3
    let N₁ := -2*c*a*(1-c*x)
    let N₂ := 2*(c*a)^2
    let L := b/y+b/y+(-c*b)/(2-c*y)+(-c*a-c*b)/(2-c*x-c*y)
    let Q := (b/y)^2+(b/y)^2+((-c*b)/(2-c*y))^2+((-c*a-c*b)/(2-c*x-c*y))^2
    fderiv ℝ G (x,y) (a,b) = (N₁-N*L)/D ∧
      iteratedFDeriv ℝ 2 G (x,y) (fun _ => (a,b)) =
        (N₂-2*N₁*L+N*(L^2+Q))/D := by
  intro G D N N₁ N₂ L Q
  let clip (t : ℝ) := 1-c*(x+a*t)
  let numer (t : ℝ) := (clip t)^2+3
  let path (t : ℝ) := (x+a*t,y+b*t)
  have hp₀ : path 0 = (x,y) := by simp [path]
  have hp (t : ℝ) : HasDerivAt path (a,b) t := by
    simpa [path] using (((hasDerivAt_id t).const_mul a).const_add x).prodMk
      (((hasDerivAt_id t).const_mul b).const_add y)
  have hp₂ : ContDiffAt ℝ 2 path 0 := by unfold path; fun_prop
  have hHigher : iteratedDeriv 2 path 0 = 0 := by
    have hh : deriv path = fun _ => (a,b) := funext fun t => (hp t).deriv
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hh]
    simp
  have hG : ContDiffAt ℝ 2 G (x,y) := by
    unfold G outerResidue
    fun_prop (disch := positivity <;> done)
  have hNum : ContDiffAt ℝ 2 numer 0 := by unfold numer clip; fun_prop
  have hClip (t : ℝ) : HasDerivAt clip (-c*a) t := by
    have h := (((hasDerivAt_id t).const_mul a).const_add x).const_mul (-c)
    simpa [clip,sub_eq_add_neg] using h.const_add (1:ℝ)
  have hNumDeriv (t : ℝ) :
      HasDerivAt numer (2*clip t*(-c*a)) t := by
    simpa [numer] using ((hClip t).pow 2).add_const 3
  have hNum₀ : numer 0 = N := by simp [numer,clip,N]
  have hNum₁ : deriv numer 0 = N₁ := by
    rw [(hNumDeriv 0).deriv]
    simp [N₁,clip]
    ring
  have hNum₂ : iteratedDeriv 2 numer 0 = N₂ := by
    have hDeriv : deriv numer = fun t => (2*(-c*a))*clip t := by
      funext t
      rw [(hNumDeriv t).deriv]
      ring
    rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hDeriv]
    rw [((hClip 0).const_mul (2*(-c*a))).deriv]
    dsimp [N₂]
    ring
  let Qline (t : ℝ) := numer t/((y+b*t)*(y+b*t)*
    ((2-c*y)+(-c*b)*t)*((2-c*x-c*y)+(-c*a-c*b)*t))
  have hEq : G ∘ path = Qline := by
    funext t
    unfold G path Qline numer clip outerResidue
    simp only [Function.comp_apply]
    congr 1
    ring
  have hJets := linear_factor_quotient_jets hNum hy hy hcy hcxy b b (-c*b) (-c*a-c*b)
  change deriv Qline 0 = _ ∧ iteratedDeriv 2 Qline 0 = _ at hJets
  simp only [hNum₀,hNum₁,hNum₂,mul_zero,add_zero] at hJets
  rw [← hEq] at hJets
  have hFirst : HasDerivAt (G ∘ path) (fderiv ℝ G (path 0) (a,b)) 0 :=
    ((hp₀.symm ▸ hG).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (hp 0)
  rw [hFirst.deriv,iteratedDeriv_vcomp_two (hp₀.symm ▸ hG) hp₂,
    hp₀,(hp 0).deriv,hHigher,map_zero,add_zero] at hJets
  exact hJets


noncomputable section

def scalarRegularizedOuter (c m g : ℝ) (v : ℝ × ℝ) : ℝ :=
  let x := m-g
  let y := m+g
  let a := v.1
  let b := v.2
  let D := y*y*(2-c*y)*(2-c*x-c*y)
  let N := (1-c*x)^2+3
  let N₁ := -2*c*a*(1-c*x)
  let N₂ := 2*(c*a)^2
  let L := b/y+b/y+(-c*b)/(2-c*y)+(-c*a-c*b)/(2-c*x-c*y)
  let Q := (b/y)^2+(b/y)^2+((-c*b)/(2-c*y))^2+((-c*a-c*b)/(2-c*x-c*y))^2
  let R₁ := (N₁-N*L)/D
  let R₂ := (N₂-2*N₁*L+N*(L^2+Q))/D
  let e := (b-a)/2
  g^2/2*R₂-g*e*R₁+e^2*(N/D)

theorem scalar_regularized_outer_eq {c m g : ℝ} (v : ℝ × ℝ)
    (hy : m+g ≠ 0) (hcy : 2-c*(m+g) ≠ 0) (hcxy : 2-c*(m-g)-c*(m+g) ≠ 0) :
    scalarRegularizedOuter c m g v = regularizedHessian (outerResidue c) (m-g,m+g) v := by
  rcases v with ⟨a,b⟩
  obtain ⟨hFirst,hSecond⟩ := outer_residue_directional_jets hy hcy hcxy a b
  simp only [regularizedHessian,hFirst,hSecond,halfGap,scalarRegularizedOuter,outerResidue]
  ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit QuarticDepthInfima JointDirectionReduction SignedDirectionGain
open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactBranchDisagreementVolume
open private movingNormalized from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfile

def scalarCapData (rho t w r q : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let c := rho/(1-t*w)
  let m := 1-t*q
  let g := t*r
  let e := Real.sqrt 2/2
  let Rg := scalarRegularizedOuter c m g (-e,e)
  let Rm := scalarRegularizedOuter c m g (e,e)
  let Rl := scalarRegularizedOuter c m g (1,0)
  let Ru := scalarRegularizedOuter c m g (0,1)
  let mixed := movingScaledMixed rho c t w r q+(Ru-Rl)/(2*r^3)
  let separation := anchorSeparation c (t,r,q)+t^2*(Rm-Rg)/r^3
  let eig := Real.sqrt (separation^2+4*(t^2*mixed)^2)
  let gain := 2*mixed^2/(eig+separation)
  let profile :=
    r^2*CubicDepthInfima.gapSquareCoefficient c (m,g^2)+(q-w)^2*radialCoefficient c rho m+
      Rg/r^3-t^2*gain
  let axisGap := separation+t^4*gain
  let axisNorm := Real.sqrt ((t^2*mixed)^2+axisGap^2)
  (profile,mixed,separation,eig,-mixed/axisNorm,axisGap/axisNorm)

theorem scalar_cap_data_eq {rho t w r q : ℝ} :
    let c := rho/(1-t*w)
    let m := 1-t*q
    let g := t*r
    let p := (t,w,r,q)
    m+g ≠ 0 → 2-c*(m+g) ≠ 0 → 2-c*(m-g)-c*(m+g) ≠ 0 →
    scalarCapData rho t w r q =
      (movingJointProfile rho p, capMix rho p, capSep rho p, eigenvalueGap rho p,
        axisScaledMean rho p, axisGapCoord rho p) := by
  intro c m g p hy hcy hcxy
  have hOuter (v : ℝ × ℝ) := scalar_regularized_outer_eq (c := c) (m := m) (g := g) v hy hcy hcxy
  unfold scalarCapData
  change
    (let e := √2/2
     let Rg := scalarRegularizedOuter c m g (-e,e)
     let Rm := scalarRegularizedOuter c m g (e,e)
     let Rl := scalarRegularizedOuter c m g (1,0)
     let Ru := scalarRegularizedOuter c m g (0,1)
     let mixed := movingScaledMixed rho c t w r q+(Ru-Rl)/(2*r^3)
     let separation := anchorSeparation c (t,r,q)+t^2*(Rm-Rg)/r^3
     let eig := √(separation^2+4*(t^2*mixed)^2)
     let gain := 2*mixed^2/(eig+separation)
     let profile :=
       r^2*CubicDepthInfima.gapSquareCoefficient c (m,g^2)+(q-w)^2*radialCoefficient c rho m+
         Rg/r^3-t^2*gain
     let axisGap := separation+t^4*gain
     let axisNorm := √((t^2*mixed)^2+axisGap^2)
     (profile,mixed,separation,eig,-mixed/axisNorm,axisGap/axisNorm)) = _
  dsimp only
  simp only [hOuter]
  have hSep :
      anchorSeparation c (t,r,q)+t^2*
        (regularizedHessian (outerResidue c) (m-g,m+g) meanDirection-
          regularizedHessian (outerResidue c) (m-g,m+g) gapDirection)/r^3 =
        capSep rho p := by
    simp only [capSep,movingCap,p,jointSeparation,outerScaledDiagonal]
    change _ = anchorSeparation c (t,r,q)+t^2*
      (regularizedHessian (outerResidue c) (m-g,m+g) meanDirection/r^3-
        regularizedHessian (outerResidue c) (m-g,m+g) gapDirection/r^3)
    ring
  have hMix :
      movingScaledMixed rho c t w r q+
        (regularizedHessian (outerResidue c) (m-g,m+g) (0,1)-
          regularizedHessian (outerResidue c) (m-g,m+g) (1,0))/(2*r^3) =
        capMix rho p := rfl
  change _ = _
  rw [show ((√2/2,√2/2) : ℝ × ℝ) = meanDirection from rfl,
    show ((-(√2/2),√2/2) : ℝ × ℝ) = gapDirection from rfl]
  rw [hMix,hSep]
  have hEig : √((capSep rho p)^2+4*(t^2*capMix rho p)^2) = eigenvalueGap rho p := rfl
  rw [hEig]
  have hGain : 2*(capMix rho p)^2/(eigenvalueGap rho p+capSep rho p) = capGain rho p := rfl
  rw [hGain]
  rfl


def scalarRotatedData (rho t w : ℝ) (x y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let ref := scalarCapData rho t w x.1 x.2
  let sample := scalarCapData rho t w y.1 y.2
  let (p, mixed, sep, eig, u, v) := sample
  let ix := ref.2.2.2.2.1
  let iy := ref.2.2.2.2.2
  let contrast := u*iy-v*ix
  let energy := p-ref.1+t^2*eig*contrast^2
  let rotatedMixed := -sep*ix*iy+mixed*((t^2*ix)^2-iy^2)
  let rotatedGap := sep*(iy^2-(t^2*ix)^2)-4*t^4*mixed*ix*iy
  (energy,rotatedMixed,rotatedGap)

theorem scalar_rotated_data_eq {rho t w : ℝ} {x y : ℝ × ℝ} :
    let c := rho/(1-t*w)
    let lower (z : ℝ × ℝ) := 1-t*z.2-t*z.1
    let upper (z : ℝ × ℝ) := 1-t*z.2+t*z.1
    (∀ z ∈ ({x,y} : Set (ℝ × ℝ)), upper z ≠ 0 ∧ 2-c*upper z ≠ 0 ∧
      2-c*lower z-c*upper z ≠ 0) →
    scalarRotatedData rho t w x y =
      (normalizedReferenceExcess rho w (t,x,y),
        scaledRotatedMixed rho w (t,x,y),rotatedSeparation rho w (t,x,y)) := by
  intro c lower upper h
  have hx := h x (by simp)
  have hy := h y (by simp)
  unfold scalarRotatedData
  rw [scalar_cap_data_eq hx.1 hx.2.1 hx.2.2,
    scalar_cap_data_eq hy.1 hy.2.1 hy.2.2]
  dsimp only
  simp only [normalizedReferenceExcess,scaledRotatedMixed,rotatedSeparation]
  congr 2
  ring

end
