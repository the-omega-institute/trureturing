/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Taylor/StationaryProfile
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Third-order Taylor approximation of the actual stationary depth branch. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.StationarySeries
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.ScalarProfile

open Filter Asymptotics
open scoped Topology ContDiff Nat Interval
open Finsupp MvPowerSeries
open Polynomial
namespace NymanTaylor

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction
open MovingCapWeakGap.ContactProfile
open private P from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open private anchorSeparation_zero_pos from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.JointDirectionReduction

noncomputable section

abbrev Expression (ι : Type*) := TaylorExpression ι

variable {ι : Type*}

instance (n : ℕ) : OfNat (Expression ι) n := ⟨.const n⟩
instance : Add (Expression ι) := ⟨.add⟩
instance : Sub (Expression ι) := ⟨.sub⟩
instance : Mul (Expression ι) := ⟨.mul⟩
instance : Div (Expression ι) := ⟨fun a b => .mul a (.inv b)⟩
instance : Neg (Expression ι) := ⟨fun a => .sub 0 a⟩
def pow : (Expression ι) → ℕ → (Expression ι)
  | _, 0 => 1
  | a, n + 1 => pow a n * a
instance : Pow (Expression ι) ℕ := ⟨pow⟩

@[simp] theorem eval_const (x : ι → ℝ) (c : ℝ) :
    TaylorExpression.eval x (.const c) = c := rfl

@[simp] theorem eval_coord (x : ι → ℝ) (i : ι) :
    TaylorExpression.eval x (.coord i) = x i := rfl

@[simp] theorem eval_nat (x : ι → ℝ) (n : ℕ) :
    TaylorExpression.eval x (OfNat.ofNat n : (Expression ι)) = n := rfl

@[simp] theorem eval_add (x : ι → ℝ) (a b : (Expression ι)) :
    TaylorExpression.eval x (a+b) = TaylorExpression.eval x a + TaylorExpression.eval x b := rfl

@[simp] theorem eval_sub (x : ι → ℝ) (a b : (Expression ι)) :
    TaylorExpression.eval x (a-b) = TaylorExpression.eval x a - TaylorExpression.eval x b := rfl

@[simp] theorem eval_mul (x : ι → ℝ) (a b : (Expression ι)) :
    TaylorExpression.eval x (a*b) = TaylorExpression.eval x a * TaylorExpression.eval x b := rfl

@[simp] theorem eval_div (x : ι → ℝ) (a b : (Expression ι)) :
    TaylorExpression.eval x (a/b) = TaylorExpression.eval x a / TaylorExpression.eval x b := rfl

@[simp] theorem eval_neg (x : ι → ℝ) (a : (Expression ι)) :
    TaylorExpression.eval x (-a) = -TaylorExpression.eval x a := by
  rw [show -a = (0 : (Expression ι)) - a from rfl, eval_sub]
  have h0 : TaylorExpression.eval x (0 : (Expression ι)) = 0 := by simpa only [Nat.cast_zero] using eval_nat x 0
  rw [h0, zero_sub]

@[simp] theorem eval_pow (x : ι → ℝ) (a : (Expression ι)) (n : ℕ) :
    TaylorExpression.eval x (a^n) = TaylorExpression.eval x a ^ n := by
  induction n with
  | zero =>
    rw [show a ^ (0 : ℕ) = (1 : (Expression ι)) from rfl, pow_zero]
    simpa only [Nat.cast_one] using eval_nat x 1
  | succ n ih =>
    change TaylorExpression.eval x (a^n*a) = _
    rw [eval_mul, ih, pow_succ]

@[simp] theorem eval_sqrt (x : ι → ℝ) (a : (Expression ι)) :
    TaylorExpression.eval x (.sqrt a) = √(TaylorExpression.eval x a) := rfl

def regularizedOuter (c m g a b : (Expression ι)) : (Expression ι) :=
  let lower := m-g
  let upper := m+g
  let denominator := upper*upper*(2-c*upper)*(2-c*lower-c*upper)
  let numerator := (1-c*lower)^2+3
  let numeratorFirst := -2*c*a*(1-c*lower)
  let numeratorSecond := 2*(c*a)^2
  let slopes := b/upper+b/upper+(-c*b)/(2-c*upper)+(-c*a-c*b)/(2-c*lower-c*upper)
  let slopesSq := (b/upper)^2+(b/upper)^2+((-c*b)/(2-c*upper))^2+
    ((-c*a-c*b)/(2-c*lower-c*upper))^2
  let first := (numeratorFirst-numerator*slopes)/denominator
  let second := (numeratorSecond-2*numeratorFirst*slopes+numerator*(slopes^2+slopesSq))/denominator
  let direction := (b-a)/2
  g^2/2*second-g*direction*first+direction^2*(numerator/denominator)

def radial (c rho m : (Expression ι)) : (Expression ι) :=
  let u (x : (Expression ι)) := (1-x)*x^5
  let p := 8-7*rho+6*rho^2
  let h := c*m-rho
  c^7*(6*u rho-p*(10*rho^3-15*rho^4)+
      p*h*((20*rho^3-10*rho^2)+(15*rho^2-5*rho)*h+(6*rho-1)*h^2+h^3))/(2*u rho*u (c*m))

def gapCoefficient (c m g : (Expression ι)) : (Expression ι) :=
  let x := c*m
  let s := g^2/m^2
  let p := 6*x^2-7*x+8
  (60*x^2-66*x+72+(6*x^2-3*x-6*p)*s+4*p*s^2-p*s^3)/(2*m^7*(1-x)*(1-s)^4)

def separation (c m g : (Expression ι)) : (Expression ι) :=
  let x := c*m
  let j := g/m
  let mean := j^6*x^3+6*j^4*x^4-22*j^4*x^3+18*j^4*x^2-j^4*x+
    36*j^2*x^4-99*j^2*x^3+108*j^2*x^2-74*j^2*x+24*j^2+
    6*x^4-24*x^3+66*x^2-69*x+24
  let gap := (1-x)^2*(6*j^4*x^2-3*j^4*x+36*j^2*x^2-38*j^2*x+40*j^2+6*x^2-7*x+8)
  let denominator := 2*(m^5*(1-x)^3*(1-j^2)^4)
  mean/denominator-gap/denominator

def scaledMixed (rho c t w r q : (Expression ι)) : (Expression ι) :=
  let u := c*(q-w)
  let m := 1-t*q
  let x := c*m
  let j := t*r/m
  let a := -76+106*rho-72*rho^2-(53-72*rho)*t*u-24*(t*u)^2
  let k := 24*x^3-42*x^2+20*x-8
  r*(u*a+t*r^2*k/m^2-t^3*r^4*x^2/m^4)/(2*m^6*(1-x)^2*(1-j^2)^4)

def capDataExpression (rho : ℝ) (t w r q : Expression ι) :
    Expression ι × Expression ι × Expression ι × Expression ι × Expression ι × Expression ι :=
  let rhoE := TaylorExpression.const rho
  let c := rhoE/(1-t*w)
  let m := 1-t*q
  let g := t*r
  let e := TaylorExpression.const (√(2:ℝ)/2)
  let Rg := regularizedOuter c m g (-e) e
  let Rm := regularizedOuter c m g e e
  let Rl := regularizedOuter c m g 1 0
  let Ru := regularizedOuter c m g 0 1
  let mixed := scaledMixed rhoE c t w r q+(Ru-Rl)/(2*r^3)
  let sep := separation c m g+t^2*(Rm-Rg)/r^3
  let eig := TaylorExpression.sqrt (sep^2+4*(t^2*mixed)^2)
  let gain := 2*mixed^2/(eig+sep)
  let profile := r^2*gapCoefficient c m g+(q-w)^2*radial c rhoE m+Rg/r^3-t^2*gain
  let axisGap := sep+t^4*gain
  let axisNorm := TaylorExpression.sqrt ((t^2*mixed)^2+axisGap^2)
  (profile, mixed, sep, eig, -mixed/axisNorm, axisGap/axisNorm)

def profileExpression (rho k : ℝ) : Expression (Fin 4) :=
  let kE := TaylorExpression.const k
  (capDataExpression rho (.coord 0) (kE + .coord 1) (kE + .coord 2) (kE + .coord 3)).1

private theorem eval_profileExpression (rho k : ℝ) (x : Fin 4 → ℝ) :
    TaylorExpression.eval x (profileExpression rho k) =
      (scalarCapData rho (x 0) (k+x 1) (k+x 2) (k+x 3)).1 := by
  simp [profileExpression, capDataExpression, regularizedOuter, radial, gapCoefficient, separation, scaledMixed,
    scalarCapData, scalarRegularizedOuter, CubicDepthInfima.gapSquareCoefficient,
    radialCoefficient, P, U, anchorSeparation, meanDiagonal, gapDiagonal, D, meanEntry, gapEntry,
    movingScaledMixed, TaylorExpression.eval]

@[simp] private theorem defined_const (a : ℝ) :
    (TaylorExpression.const (ι := ι) a).DefinedAtZero := trivial
@[simp] private theorem defined_coord (a : ι) :
    (TaylorExpression.coord a).DefinedAtZero := trivial
@[simp] private theorem defined_nat (n : ℕ) :
    (OfNat.ofNat n : (Expression ι)).DefinedAtZero := trivial
@[simp] private theorem defined_add (a b : (Expression ι)) :
    (a+b).DefinedAtZero ↔ a.DefinedAtZero ∧ b.DefinedAtZero := Iff.rfl
@[simp] private theorem defined_sub (a b : (Expression ι)) :
    (a-b).DefinedAtZero ↔ a.DefinedAtZero ∧ b.DefinedAtZero := Iff.rfl
@[simp] private theorem defined_mul (a b : (Expression ι)) :
    (a*b).DefinedAtZero ↔ a.DefinedAtZero ∧ b.DefinedAtZero := Iff.rfl
@[simp] private theorem defined_div (a b : (Expression ι)) :
    (a/b).DefinedAtZero ↔
      a.DefinedAtZero ∧ (b.DefinedAtZero ∧ TaylorExpression.eval 0 b ≠ 0) := Iff.rfl
@[simp] private theorem defined_neg (a : (Expression ι)) :
    (-a).DefinedAtZero ↔ a.DefinedAtZero := by
  change True ∧ a.DefinedAtZero ↔ _
  simp only [true_and]
@[simp] private theorem defined_pow_succ (a : (Expression ι)) (n : ℕ) :
    (a^(n+1)).DefinedAtZero ↔ (a^n).DefinedAtZero ∧ a.DefinedAtZero := Iff.rfl
@[simp] private theorem defined_pow_zero (a : (Expression ι)) : (a^(0:ℕ)).DefinedAtZero := trivial
@[simp] private theorem defined_sqrt (a : (Expression ι)) :
    (TaylorExpression.sqrt a).DefinedAtZero ↔
      a.DefinedAtZero ∧ 0 < TaylorExpression.eval 0 a := Iff.rfl

private theorem profileExpression_defined {rho k : ℝ}
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k) :
    (profileExpression rho k).DefinedAtZero := by
  have h1 : 0 < 1-rho := sub_pos.mpr hRho.2
  have h2 : 0 < 2-rho := by linarith [hRho.2]
  have h3 : 0 < 2-rho-rho := by linarith [hRho.2]
  have hSep := anchorSeparation_zero_pos (r := k) (q := k) hRho.2
  simp [anchorSeparation, meanDiagonal, gapDiagonal, D, meanEntry, gapEntry] at hSep
  have hPos := sub_pos.mpr hSep
  have hPosSq := pow_pos hPos 2
  simp [profileExpression, capDataExpression, regularizedOuter, radial, gapCoefficient, separation, scaledMixed,
    TaylorExpression.eval, hRho.1.ne', h1.ne', h2.ne', h3.ne', hk.ne',
    hPosSq, hPos.ne', Real.sqrt_sq hPos.le]
  repeat' first | apply And.intro | exact trivial

private def centeredProfile (rho k : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  movingJointProfile rho (x 0, k+x 1, k+x 2, k+x 3)

theorem centered_profile_taylor {rho k : ℝ}
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k) :
    AnalyticAt ℝ (centeredProfile rho k) 0 ∧
      HasTruncatedTaylor 4 (centeredProfile rho k) (profileExpression rho k).series := by
  have h := (profileExpression rho k).checkedTaylor (profileExpression_defined hRho hk) 4 (by decide)
  let c (x : Fin 4 → ℝ) := rho/(1-x 0*(k+x 1))
  let m (x : Fin 4 → ℝ) := 1-x 0*(k+x 3)
  let g (x : Fin 4 → ℝ) := x 0*(k+x 2)
  have hc : ContinuousAt c 0 := by unfold c; fun_prop (disch := simp)
  have hm : ContinuousAt m 0 := by unfold m; fun_prop
  have hg : ContinuousAt g 0 := by unfold g; fun_prop
  have hLower : ContinuousAt (m-g) 0 := hm.sub hg
  have hUpper : ContinuousAt (m+g) 0 := hm.add hg
  have h2 : ContinuousAt (fun x => 2-c x*(m x+g x)) 0 := continuousAt_const.sub (hc.mul hUpper)
  have h3 : ContinuousAt (fun x => 2-c x*(m x-g x)-c x*(m x+g x)) 0 :=
    (continuousAt_const.sub (hc.mul hLower)).sub (hc.mul hUpper)
  have hUp₀ : 0 < (m+g) 0 := by simp [m,g]
  have h2₀ : 0 < 2-c 0*(m 0+g 0) := by simp [c,m,g]; linarith [hRho.2]
  have h3₀ : 0 < 2-c 0*(m 0-g 0)-c 0*(m 0+g 0) := by simp [c,m,g]; linarith [hRho.2]
  have hEq : (fun x => TaylorExpression.eval x (profileExpression rho k)) =ᶠ[𝓝 0] centeredProfile rho k := by
    filter_upwards [hUpper.eventually_const_lt hUp₀, h2.eventually_const_lt h2₀,
      h3.eventually_const_lt h3₀] with x hUp hSecond hThird
    rw [eval_profileExpression]
    exact congrArg Prod.fst (scalar_cap_data_eq hUp.ne' hSecond.ne' hThird.ne')
  exact ⟨h.1.congr hEq, h.2.congr hEq⟩


open MovingCapWeakGap.ContactCurve

private def depthInclusion : (ℝ × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ]

private theorem depthInclusion_lower : depthInclusion (1, 0) = Pi.single 2 1 := by
  ext i
  fin_cases i <;> norm_num [depthInclusion, Pi.single_apply]

private theorem depthInclusion_upper : depthInclusion (0, 1) = Pi.single 3 1 := by
  ext i
  fin_cases i <;> norm_num [depthInclusion, Pi.single_apply]

private theorem centered_gradient_eq {rho k : ℝ} {x : Fin 4 → ℝ}
    (hProfile : DifferentiableAt ℝ (centeredProfile rho k) x) :
    movingGradient rho ((x 0,k+x 1),(k+x 2,k+x 3)) =
      (fderiv ℝ (centeredProfile rho k) x (Pi.single 2 1),
        fderiv ℝ (centeredProfile rho k) x (Pi.single 3 1)) := by
  let z := (k+x 2,k+x 3)
  let path (y : ℝ × ℝ) := x + depthInclusion (y-z)
  have hp₀ : path z = x := by simp [path]
  have hp : HasFDerivAt path depthInclusion z := by
    have h := depthInclusion.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)
    simpa only [path, ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using h.const_add x
  have hFunction : centeredProfile rho k ∘ path = fun y => movingJointProfile rho (x 0,k+x 1,y) := by
    funext y
    simp [centeredProfile, path, depthInclusion, z]
    congr 2
    all_goals ring
  have hDeriv := ((hp₀.symm ▸ hProfile).hasFDerivAt.comp z hp)
  rw [hFunction, hp₀] at hDeriv
  unfold movingGradient depthGradient
  rw [hDeriv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, depthInclusion_lower, depthInclusion_upper]

theorem centered_gradient_taylor {rho k : ℝ}
    (hRho : rho ∈ Set.Ioo 0 1) (hk : 0 < k) :
    let G (x : Fin 4 → ℝ) := movingGradient rho ((x 0,k+x 1),(k+x 2,k+x 3))
    let P := (profileExpression rho k).series
    HasTruncatedTaylor 3 (fun x => (G x).1) (MvPowerSeries.pderiv 2 P) ∧
      HasTruncatedTaylor 3 (fun x => (G x).2) (MvPowerSeries.pderiv 3 P) := by
  intro G P
  obtain ⟨ha, ht⟩ := centered_profile_taylor hRho hk
  have hEq : (fun x : Fin 4 → ℝ =>
    (fderiv ℝ (centeredProfile rho k) x (Pi.single 2 1),
      fderiv ℝ (centeredProfile rho k) x (Pi.single 3 1))) =ᶠ[𝓝 0] G := by
    filter_upwards [ha.eventually_analyticAt] with x hx
    exact (centered_gradient_eq hx.differentiableAt).symm
  exact ⟨(HasTruncatedTaylor.pderiv ha ht 2).congr (hEq.mono fun _ hx => congrArg Prod.fst hx),
    (HasTruncatedTaylor.pderiv ha ht 3).congr (hEq.mono fun _ hx => congrArg Prod.snd hx)⟩


private def stationaryInputSeries (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) :
    Fin 4 → MvPowerSeries (Fin 2) ℝ := ![MvPowerSeries.X 0, MvPowerSeries.X 1, s 0, s 1]

private def stationaryCandidate (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) (y : Fin 2 → ℝ) :
    Fin 4 → ℝ := ![y 0, y 1, ((s 0).truncTotal 4).eval y, ((s 1).truncTotal 4).eval y]

theorem actual_stationary_approximation {rho k : ℝ} {branch : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContinuousAt branch (0,k)) (hx₀ : branch (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,branch p) = 0)
    (s : Fin 2 → MvPowerSeries (Fin 2) ℝ) (hs : ∀ i, (s i).constantCoeff = 0)
    (hLower : ((MvPowerSeries.pderiv (2 : Fin 4) (profileExpression rho k).series).subst
      (stationaryInputSeries s)).truncTotal 4 = 0)
    (hUpper : ((MvPowerSeries.pderiv (3 : Fin 4) (profileExpression rho k).series).subst
      (stationaryInputSeries s)).truncTotal 4 = 0) :
    (fun y : Fin 2 → ℝ => branch (y 0,k+y 1) -
      (k+(stationaryCandidate s y) 2,k+(stationaryCandidate s y) 3)) =o[𝓝 0]
      fun y => ‖y‖ ^ (3 : ℕ) := by
  obtain ⟨hRho,hA,_,hD,hkPos,_,hLin,_⟩ := moving_stationary_branch hRoot hk
  let Q := stationaryCandidate s
  let input := stationaryInputSeries s
  have hConst (i : Fin 4) : (input i).constantCoeff = 0 := by
    fin_cases i <;> simp [input, stationaryInputSeries, hs]
  have hQ₀ : Q 0 = 0 := by
    ext i
    fin_cases i <;>
      simp [Q, stationaryCandidate, MvPolynomial.eval_zero,
        MvPowerSeries.constantCoeff_truncTotal_eq_ite, hs]
  have hQD : DifferentiableAt ℝ Q 0 := by
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    · change DifferentiableAt ℝ (fun y : Fin 2 → ℝ => y 0) 0; fun_prop
    · change DifferentiableAt ℝ (fun y : Fin 2 → ℝ => y 1) 0; fun_prop
    · exact (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
        ((s 0).truncTotal 4) 0 (Set.mem_univ _)).differentiableAt
    · exact (AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))
        ((s 1).truncTotal 4) 0 (Set.mem_univ _)).differentiableAt
  have hTQ : Tendsto Q (𝓝 0) (𝓝 0) := by rw [← hQ₀]; exact hQD.continuousAt
  have hOQ : Q =O[𝓝 0] (id : (Fin 2 → ℝ) → Fin 2 → ℝ) := by
    simpa only [hQ₀, sub_zero, id_def] using! hQD.isBigO_sub
  have hCoordinates (i : Fin 4) : HasTruncatedTaylor 3 (fun y => Q y i) (input i) := by
    fin_cases i
    · exact HasTruncatedTaylor.coord 3 (by decide) 0
    · exact HasTruncatedTaylor.coord 3 (by decide) 1
    · change HasTruncatedTaylor 3 (fun y => ((s 0).truncTotal 4).eval y) (s 0)
      simp only [HasTruncatedTaylor, sub_self]
      exact isLittleO_zero _ _
    · change HasTruncatedTaylor 3 (fun y => ((s 1).truncTotal 4).eval y) (s 1)
      simp only [HasTruncatedTaylor, sub_self]
      exact isLittleO_zero _ _
  obtain ⟨hG₁,hG₂⟩ := centered_gradient_taylor hRho hkPos
  let a (y : Fin 2 → ℝ) := (y 0,k+y 1)
  let b (y : Fin 2 → ℝ) := branch (a y)
  let c (y : Fin 2 → ℝ) := (k+Q y 2,k+Q y 3)
  let G := movingGradient rho
  have hResidual₁ := HasTruncatedTaylor.comp hG₁ hCoordinates hTQ hOQ hConst
  have hResidual₂ := HasTruncatedTaylor.comp hG₂ hCoordinates hTQ hOQ hConst
  unfold HasTruncatedTaylor at hResidual₁ hResidual₂
  change (fun y => (G (a y,c y)).1 -
    (((MvPowerSeries.pderiv (2 : Fin 4) (profileExpression rho k).series).subst input).truncTotal 4).eval y)
    =o[𝓝 0] (fun y => ‖y‖ ^ (3 : ℕ)) at hResidual₁
  change (fun y => (G (a y,c y)).2 -
    (((MvPowerSeries.pderiv (3 : Fin 4) (profileExpression rho k).series).subst input).truncTotal 4).eval y)
    =o[𝓝 0] (fun y => ‖y‖ ^ (3 : ℕ)) at hResidual₂
  have hResidual : (fun y => G (a y,c y)) =o[𝓝 0] fun y => ‖y‖ ^ (3 : ℕ) := by
    rw [show (fun y => G (a y,c y)) = (fun y => ((G (a y,c y)).1,(G (a y,c y)).2)) from rfl]
    apply IsLittleO.prod_left
    · simpa only [input, hLower, map_zero, sub_zero] using hResidual₁
    · simpa only [input, hUpper, map_zero, sub_zero] using hResidual₂
  have ha : Tendsto a (𝓝 0) (𝓝 (0,k)) := by
    have ha' : Continuous a := by unfold a; fun_prop
    simpa [a] using (ha'.continuousAt (x := 0)).tendsto
  have hb : Tendsto (fun y => (a y,b y)) (𝓝 0) (𝓝 ((0,k),(k,k))) := by
    exact ha.prodMk_nhds (by simpa only [b, Function.comp_def, hx₀] using hx.tendsto.comp ha)
  have hc : Tendsto (fun y => (a y,c y)) (𝓝 0) (𝓝 ((0,k),(k,k))) := by
    have h : Continuous (fun z : Fin 4 → ℝ => (k+z 2,k+z 3)) := by fun_prop
    exact ha.prodMk_nhds (by
      simpa only [c, Function.comp_def, Pi.zero_apply, add_zero] using
        (h.continuousAt (x := 0)).tendsto.comp hTQ)
  obtain ⟨L,hL⟩ := diagonalMap_invertible (mul_ne_zero (by norm_num : (10 : ℝ) ≠ 0) hA.ne')
    (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD.ne')
  have hG := (moving_gradient_smooth (w := k) (q := k) hRho hkPos.ne').hasStrictFDerivAt
    (by norm_num)
  have hD' (v : ℝ × ℝ) : fderiv ℝ G ((0,k),(k,k)) (0,v) = L v := by
    change (fderiv ℝ G ((0,k),(k,k)) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) v = _
    exact congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => M v) (hLin.trans hL.symm)
  exact implicit_error_isLittleO_of_residual hG L hD' hb hc (ha.eventually hStat) hResidual


def stationaryGradientSeries (rho k : ℝ) (i : Fin 2) : MvPowerSeries (Fin 4) ℝ :=
  MvPowerSeries.pderiv (if i = 0 then 2 else 3) (profileExpression rho k).series

def stationaryCurvature (rho : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then 10*anchorScaleCoefficient rho 1 else 2*radialCoefficient rho rho 1

private def profileInputLinear : (Fin 4 → ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let proj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ((proj 0).prod (proj 1)).prod ((proj 2).prod (proj 3))

private def profileInput (k : ℝ) (y : Fin 4 → ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  ((0,k),(k,k)) + profileInputLinear y

private theorem profileInput_formula (k : ℝ) (y : Fin 4 → ℝ) :
    profileInput k y = ((y 0,k+y 1),(k+y 2,k+y 3)) := by
  simp [profileInput, profileInputLinear]

private theorem coord_coeff_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {p : MvPowerSeries ι ℝ} {n : ℕ}
    (hf : AnalyticAt ℝ f 0) (h : HasTruncatedTaylor (n+1) f p) (hn : 0 < n) (j : ι) :
    p.coeff (single j 1) = fderiv ℝ f 0 (Pi.single j 1) := by
  have h' := (HasTruncatedTaylor.pderiv hf h j).constantCoeff_eq hn
  simpa only [← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv, zero_add,
    Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one] using h'

private theorem centered_gradient_component_taylor {rho k : ℝ} (i : Fin 2)
    (hRho : rho ∈ Set.Ioo 0 1) (hkPos : 0 < k) :
    let f (y : Fin 4 → ℝ) := if i = 0 then (movingGradient rho (profileInput k y)).1
      else (movingGradient rho (profileInput k y)).2
    AnalyticAt ℝ f 0 ∧ HasTruncatedTaylor 3 f (stationaryGradientSeries rho k i) := by
  intro f
  obtain ⟨ha, ht⟩ := centered_profile_taylor hRho hkPos
  let j : Fin 4 := if i = 0 then 2 else 3
  let e : Fin 4 → ℝ := Pi.single j 1
  have hA : AnalyticAt ℝ (fun x => fderiv ℝ (centeredProfile rho k) x e) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ e).analyticAt _ |>.comp (x := 0) ha.fderiv
  have hEq : (fun x => fderiv ℝ (centeredProfile rho k) x e) =ᶠ[𝓝 0] f := by
    filter_upwards [ha.eventually_analyticAt] with x hx
    have h := centered_gradient_eq hx.differentiableAt
    fin_cases i
    · simpa [f, j, e, profileInput_formula] using (congrArg Prod.fst h).symm
    · simpa [f, j, e, profileInput_formula, show (1 : Fin 2) ≠ 0 by decide] using (congrArg Prod.snd h).symm
  exact ⟨hA.congr hEq, (HasTruncatedTaylor.pderiv ha ht j).congr hEq⟩

theorem actual_stationary_series {rho k : ℝ} {branch : ℝ × ℝ → ℝ × ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hx : ContinuousAt branch (0,k)) (hx₀ : branch (0,k) = (k,k))
    (hStat : ∀ᶠ p in 𝓝 (0,k), movingGradient rho (p,branch p) = 0) :
    let s := stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3
    (fun y : Fin 2 → ℝ => branch (y 0,k+y 1) -
      (k+((s 0).truncTotal 4).eval y,k+((s 1).truncTotal 4).eval y)) =o[𝓝 0]
      fun y => ‖y‖ ^ (3 : ℕ) := by
  intro s
  obtain ⟨hRho,hA,_,hD,hkPos,_,hLin,_⟩ := moving_stationary_branch hRoot hk
  let G := movingGradient rho
  let p := stationaryGradientSeries rho k
  let d := stationaryCurvature rho
  have hG₀ : G ((0,k),(k,k)) = 0 := by
    simpa [G, hx₀] using hStat.self_of_nhds
  have hConst (i : Fin 2) : (p i).constantCoeff = 0 := by
    have h := (centered_gradient_component_taylor i hRho hkPos).2.constantCoeff_eq (by decide)
    simpa [p, G, profileInput_formula, hG₀] using h
  have hd (i : Fin 2) : d i ≠ 0 := by
    fin_cases i <;> simp [d, stationaryCurvature, hA.ne', hD.ne']
  have hD0 : DifferentiableAt ℝ G ((0,k),(k,k)) :=
    (moving_gradient_smooth (w := k) (q := k) hRho hkPos.ne').differentiableAt (by norm_num)
  let z : (ℝ × ℝ) × (ℝ × ℝ) := ((0,k),(k,k))
  have hI₀ : profileInput k 0 = z := by simp [profileInput, z]
  have hI : HasFDerivAt (profileInput k) profileInputLinear 0 :=
    profileInputLinear.hasFDerivAt.const_add z
  have hG : HasFDerivAt (G ∘ profileInput k)
      (fderiv ℝ G z ∘L profileInputLinear) 0 := by
    change DifferentiableAt ℝ G z at hD0
    have h := (hI₀.symm ▸ hD0).hasFDerivAt.comp 0 hI
    rw [hI₀] at h
    exact h
  have hG₁ : fderiv ℝ (fun y => (G (profileInput k y)).1) 0 =
      ContinuousLinearMap.fst ℝ ℝ ℝ ∘L (fderiv ℝ G z ∘L profileInputLinear) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hG).fderiv
  have hG₂ : fderiv ℝ (fun y => (G (profileInput k y)).2) 0 =
      ContinuousLinearMap.snd ℝ ℝ ℝ ∘L (fderiv ℝ G z ∘L profileInputLinear) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0 hG).fderiv
  have hLin₁ : profileInputLinear (Pi.single 2 (1:ℝ)) = (0,(1,0)) := by
    norm_num [profileInputLinear, Pi.single_apply]
  have hLin₂ : profileInputLinear (Pi.single 3 (1:ℝ)) = (0,(0,1)) := by
    norm_num [profileInputLinear, Pi.single_apply]
  have hLinEval (v : ℝ × ℝ) : fderiv ℝ G z (0,v) =
      diagonalMap (10*anchorScaleCoefficient rho 1) (2*radialCoefficient rho rho 1) v :=
    congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ => T v) hLin
  have hCoeff (i : Fin 2) (j : Fin 4) : (p i).coeff (single j 1) =
      fderiv ℝ (fun y => if i = 0 then (G (profileInput k y)).1 else (G (profileInput k y)).2)
        0 (Pi.single j 1) := by
    obtain ⟨h1,h2⟩ := centered_gradient_component_taylor i hRho hkPos
    exact coord_coeff_eq_fderiv (n := 2) h1 h2 (by decide) j
  have hLower (i : Fin 2) : (p i).coeff (single (2 : Fin 4) 1) = if i = 0 then d i else 0 := by
    rw [hCoeff]
    fin_cases i <;>
      simp [hG₁,hG₂,hLin₁,hLinEval,diagonalMap,d,stationaryCurvature]
  have hUpper (i : Fin 2) : (p i).coeff (single (3 : Fin 4) 1) = if i = 1 then d i else 0 := by
    rw [hCoeff]
    fin_cases i <;>
      simp [hG₁,hG₂,hLin₂,hLinEval,diagonalMap,d,stationaryCurvature]
  obtain ⟨hs, hOrder⟩ := stationarySeries_residual_order p d hConst hd hLower hUpper 3
  have hTrunc (i : Fin 2) : (stationaryResidual p s i).truncTotal 4 = 0 := by
    ext a
    by_cases ha : a.degree < 4
    · rw [coeff_truncTotal _ ha, MvPolynomial.coeff_zero]
      exact coeff_of_lt_order ((Nat.cast_lt.mpr ha).trans_le (hOrder i))
    · simp [coeff_truncTotal_eq_zero _ (Nat.le_of_not_gt ha)]
  exact actual_stationary_approximation hRoot hk hx hx₀ hStat s hs (hTrunc 0) (hTrunc 1)


end
end NymanTaylor
