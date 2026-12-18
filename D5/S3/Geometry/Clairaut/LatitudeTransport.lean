/- GID: D5/S3/Geometry/Clairaut/LatitudeTransport
   generality: G
   mirror-B: D5/B/S3/Geometry/Clairaut/LatitudeTransport
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Common Clairaut endpoint data and the cubic difference of frame integrals. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import D5.S3.Geometry.Clairaut.ParameterIntegration

/-! Regular Clairaut shooting and cubic transport differences. -/

namespace D5.S3.Geometry.Clairaut

open MeasureTheory Set
open scoped Interval

/-- If two latitude graphs have equal total azimuth, the difference of their transport
integrals is cubic in the latitude span, with coefficient given by a centered moment. -/
private theorem centered_transport_moment {d c w₀ : ℝ} {s b Δ : ℝ → ℝ}
    (hs : ContinuousOn s (Icc (0:ℝ) 1)) (hb : ContinuousOn b (Icc (0:ℝ) 1))
    (hΔ : ∀ t ∈ Icc (0:ℝ) 1, Δ t = c+d*b t)
    (hMatch : (∫ t in (0:ℝ)..1, Δ t) = 0) :
    d * (∫ t in (0:ℝ)..1, (w₀+d*s t)*Δ t) =
      d^3 * ((∫ t in (0:ℝ)..1, s t * b t) -
        (∫ t in (0:ℝ)..1, s t) * (∫ t in (0:ℝ)..1, b t)) := by
  have hbInt := hb.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hsInt := hs.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hProdInt : IntervalIntegrable (fun t => s t * b t) volume 0 1 :=
    (hs.mul hb).intervalIntegrable_of_Icc zero_le_one
  have hDEq : (∫ t in (0:ℝ)..1, Δ t) = ∫ t in (0:ℝ)..1, c+d*b t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => hΔ t ht
  rw [hDEq, intervalIntegral.integral_add (intervalIntegrable_const) (hbInt.const_mul d),
    intervalIntegral.integral_const_mul] at hMatch
  simp at hMatch
  have hExpand : (fun t => (w₀+d*s t)*(c+d*b t)) =
      fun t => (w₀*c+w₀*d*b t)+(d*c*s t+d^2*(s t*b t)) := by
    funext t
    ring
  have hProdEq : (∫ t in (0:ℝ)..1, (w₀+d*s t)*Δ t) =
      ∫ t in (0:ℝ)..1, (w₀+d*s t)*(c+d*b t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => congrArg ((w₀+d*s t)* ·) (hΔ t ht)
  rw [hProdEq,hExpand,
    intervalIntegral.integral_add
      (intervalIntegrable_const.add (hbInt.const_mul (w₀*d)))
      ((hsInt.const_mul (d*c)).add (hProdInt.const_mul (d^2))),
    intervalIntegral.integral_add intervalIntegrable_const (hbInt.const_mul (w₀*d)),
    intervalIntegral.integral_add (hsInt.const_mul (d*c)) (hProdInt.const_mul (d^2))]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul]
  have hc : c = -d * (∫ t in (0:ℝ)..1, b t) := by linarith
  rw [hc]
  ring

/-- The centered quadratic moment of a unit latitude interval gives the factor (1/12). -/
private theorem centered_transport_linear_coefficient (a b : ℝ) :
    (∫ t in (0:ℝ)..1, (a*t)*(b*t)) -
      (∫ t in (0:ℝ)..1, a*t) * (∫ t in (0:ℝ)..1, b*t) = a*b/12 := by
  have h : (fun t : ℝ => a*t*(b*t)) = fun t => (a*b)*t^2 := by
    funext t
    ring
  have hFirst (k : ℝ) : (∫ t in (0:ℝ)..1, k*t) = k/2 := by
    rw [show (∫ t in (0:ℝ)..1, k*t) =
      k * (∫ t in (0:ℝ)..1, t) from intervalIntegral.integral_const_mul k id,
      integral_id]
    ring
  rw [h,hFirst a,hFirst b,intervalIntegral.integral_const_mul (a*b) (fun t => t^2),integral_pow]
  norm_num
  ring

/-- At equal local azimuth slopes the latitude derivatives for the physical and round
sections differ by the stated regular coefficient. -/
private theorem equal_slope_latitude_derivative_contrast {b c f m s : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hRadius : f = b*c-1/2) :
    m*s*((b/f)*(2 + f^2*m^2/b^2) - (1/c)*(2+c^2*m^2)) =
      m*s*(1/(f*c) - m^2/(2*b)) := by
  field_simp [hb,hc,hf]
  rw [hRadius]
  ring

open Filter Function MeasureTheory Metric Set
open scoped Interval Topology

/-- Two nearby latitude graphs with equal azimuth have a smooth divided
difference of the weighted rotations across zero latitude span. -/
private theorem smooth_connector_cubic_moment
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {weight contrast : ℝ × P → ℝ} {p : P} {n : ℕ}
    (hW : ContDiffAt ℝ (n+1 : ℕ) weight (0,p))
    (hD : ContDiffAt ℝ (n+1 : ℕ) contrast (0,p)) :
    ∃ C : ℝ × P → ℝ, ContDiffAt ℝ n C (0,p) ∧
      C (0,p) = deriv (fun s => weight (s,p)) 0 * deriv (fun s => contrast (s,p)) 0 / 12 ∧
      ∀ᶠ z in 𝓝 (0,p),
        (∫ t in (0:ℝ)..1, contrast (t*z.1,z.2)) = 0 →
        z.1 * (∫ t in (0:ℝ)..1, weight (t*z.1,z.2)*contrast (t*z.1,z.2)) = z.1^3 * C z := by
  let atZero (z : ℝ × P) := ((0:ℝ), z.2)
  have hAtZero : ContDiffAt ℝ (n+1 : ℕ) atZero (0,p) := by dsimp [atZero]; fun_prop
  obtain ⟨W,hWs,hW0,hWexact⟩ := exists_divided_germ (hW.sub (hW.comp (0,p) hAtZero)) (by simp [atZero])
  obtain ⟨D,hDs,hD0,hDexact⟩ := exists_divided_germ (hD.sub (hD.comp (0,p) hAtZero)) (by simp [atZero])
  let w (z : ℝ × P) (t : ℝ) := t * W (t*z.1,z.2)
  let d (z : ℝ × P) (t : ℝ) := t * D (t*z.1,z.2)
  let C (z : ℝ × P) := (∫ t in (0:ℝ)..1, w z t*d z t) -
    (∫ t in (0:ℝ)..1, w z t) * (∫ t in (0:ℝ)..1, d z t)
  have hWavg : ContDiffAt ℝ n (fun z => ∫ t in (0:ℝ)..1, w z t) (0,p) :=
    scale_weighted_average_contDiffAt hWs (contDiff_id (n := n))
  have hDavg : ContDiffAt ℝ n (fun z => ∫ t in (0:ℝ)..1, d z t) (0,p) :=
    scale_weighted_average_contDiffAt hDs (contDiff_id (n := n))
  have hWDavg : ContDiffAt ℝ n (fun z => ∫ t in (0:ℝ)..1, w z t*d z t) (0,p) := by
    have hI := scale_weighted_average_contDiffAt (hWs.mul hDs)
      (show ContDiff ℝ n (fun t : ℝ => t*t) by fun_prop)
    convert hI using 1
    funext z
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [w,d,smul_eq_mul]
    ring
  refine ⟨C,hWDavg.sub (hWavg.mul hDavg),?_,?_⟩
  · have hWval : W (0,p) = deriv (fun s => weight (s,p)) 0 := by
      simpa [atZero, deriv_sub_const] using hW0
    have hDval : D (0,p) = deriv (fun s => contrast (s,p)) 0 := by
      simpa [atZero, deriv_sub_const] using hD0
    rw [← hWval, ← hDval]
    simpa only [C,w,d,mul_zero, mul_comm] using
      centered_transport_linear_coefficient (W (0,p)) (D (0,p))
  · have hLocal := hWexact.and (hDexact.and
      ((hWs.eventually (by simp)).and (hDs.eventually (by simp))))
    obtain ⟨r, hr, hNear⟩ := Metric.eventually_nhds_iff.mp hLocal
    filter_upwards [Metric.ball_mem_nhds ((0,p) : ℝ × P) hr] with z hz hMatch
    have hScaled (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (t*z.1,z.2) (0,p) < r := by
      have hZ : |z.1| < r ∧ dist z.2 p < r := by
        simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using hz
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
      exact ⟨(mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hZ.1, hZ.2⟩
    have hExactWeight (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        weight (t*z.1,z.2) = weight (0,z.2) + z.1*w z t := by
      have hf := (hNear (hScaled t ht)).1
      change weight (t*z.1,z.2) - weight (0,z.2) = (t*z.1) * W (t*z.1,z.2) at hf
      dsimp [w]
      linear_combination hf
    have hExactContrast (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        contrast (t*z.1,z.2) = contrast (0,z.2) + z.1*d z t := by
      have hf := (hNear (hScaled t ht)).2.1
      change contrast (t*z.1,z.2) - contrast (0,z.2) = (t*z.1) * D (t*z.1,z.2) at hf
      dsimp [d]
      linear_combination hf
    have hWC : ContinuousOn (w z) (Icc (0:ℝ) 1) := by
      intro t ht
      exact ((continuousAt_id : ContinuousAt (id : ℝ → ℝ) t).mul
        (ContinuousAt.comp (f := fun t : ℝ => (t*z.1,z.2)) (hNear (hScaled t ht)).2.2.1.continuousAt
          (show ContinuousAt (fun t => (t*z.1,z.2)) t by fun_prop))).continuousWithinAt
    have hDC : ContinuousOn (d z) (Icc (0:ℝ) 1) := by
      intro t ht
      exact ((continuousAt_id : ContinuousAt (id : ℝ → ℝ) t).mul
        (ContinuousAt.comp (f := fun t : ℝ => (t*z.1,z.2)) (hNear (hScaled t ht)).2.2.2.continuousAt
          (show ContinuousAt (fun t => (t*z.1,z.2)) t by fun_prop))).continuousWithinAt
    have hEq : (∫ t in (0:ℝ)..1, weight (t*z.1,z.2)*contrast (t*z.1,z.2)) =
        ∫ t in (0:ℝ)..1, (weight (0,z.2)+z.1*w z t)*contrast (t*z.1,z.2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      exact congrArg (· * contrast (t*z.1,z.2)) (hExactWeight t ht)
    rw [hEq]
    exact centered_transport_moment hWC hDC hExactContrast hMatch

open Filter Function Set
open scoped Interval Topology


noncomputable def kernel (b : ℝ) (f : ℝ → ℝ) (latitude p : ℝ) : ℝ :=
  b * p / (f latitude * Real.sqrt ((f latitude)^2-p^2))

private theorem kernel_contDiffAt {f : ℝ → ℝ} {b a p : ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ n f a) (hf : 0 < f a) (hp : p^2 < (f a)^2) :
    ContDiffAt ℝ n (uncurry (kernel b f)) (a,p) := by
  have hRadius := hF.comp (a,p) (contDiffAt_fst : ContDiffAt ℝ n Prod.fst (a,p))
  have hSqrt := ((hRadius.pow 2).sub (contDiffAt_snd.pow 2)).sqrt (sub_pos.mpr hp).ne'
  exact (contDiffAt_const.mul contDiffAt_snd).div (hRadius.mul hSqrt)
    (mul_ne_zero hf.ne' (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne')

private theorem momentum_gain {f : ℝ → ℝ} {b a p : ℝ} (hb : 0 < b)
    (hf : 0 < f a) (hp : p^2 < (f a)^2) :
    0 < deriv (kernel b f a) p := by
  let r := f a
  let R := Real.sqrt (r^2-p^2)
  have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hSquare : HasDerivAt (fun v : ℝ => r^2-v^2) (-2*p) p := by
    simpa using (hasDerivAt_pow 2 p).const_sub (r^2)
  have hRoot := hSquare.sqrt (sub_pos.mpr hp).ne'
  have hDen : HasDerivAt
      (fun v : ℝ => r * Real.sqrt (r^2-v^2)) (r * ((-2*p)/(2*R))) p := hRoot.const_mul r
  have hDiv := ((hasDerivAt_id p).const_mul b).fun_div hDen (mul_pos hf hR).ne'
  change 0 < deriv (fun v => b*v/(r * Real.sqrt (r^2-v^2))) p
  simp only [id_eq,mul_one] at hDiv
  rw [hDiv.deriv]
  change 0 < (b*(r*R) - b*p*(r*((-2*p)/(2*R))))/(r*R)^2
  apply div_pos _ (by positivity)
  have hNonpos : b*p*(r*((-2*p)/(2*R))) ≤ 0 := by
    rw [show b*p*(r*((-2*p)/(2*R))) = -(b*r*p^2/R) by ring]
    exact neg_nonpos.mpr (by positivity)
  exact sub_pos.mpr (hNonpos.trans_lt (by positivity))

/-- A smooth regular warped latitude graph has a smooth momentum chart for its
signed average azimuth slope, including coincident latitude endpoints. -/
private theorem momentum_chart {f : ℝ → ℝ} {b a p : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hf : 0 < f a) (hp : p^2 < (f a)^2) (hF : ContDiffAt ℝ n f a) :
    ∃ momentum : ℝ × ℝ × ℝ → ℝ,
      ContDiffAt ℝ n momentum (kernel b f a p,a,a) ∧
      momentum (kernel b f a p,a,a) = p ∧
      ∀ᶠ z in 𝓝 (kernel b f a p,a,a),
        (∫ t in z.2.1..z.2.2, kernel b f t (momentum z)) = (z.2.2-z.2.1)*z.1 := by
  obtain ⟨Q,hQ,hDiag,hIntegral⟩ := intervalIntegral_factor_coalescing
    (kernel_contDiffAt (b := b) hF hf hp)
  let F (q : ℝ × ℝ × ℝ) := Q (q.2.1,q.2.2,q.1)
  have hFs : ContDiffAt ℝ n F (p,a,a) :=
    hQ.comp (f := fun z : ℝ × ℝ × ℝ => (z.2.1,z.2.2,z.1)) (p,a,a) (by fun_prop)
  have hSlice : (fun v => F (v,a,a)) = kernel b f a := funext (hDiag a)
  have hDerivative : deriv (fun v => F (v,a,a)) p ≠ 0 :=
    hSlice.symm ▸ (momentum_gain hb hf hp).ne'
  obtain ⟨momentum,hM,hM0,hSolve⟩ := scalar_readout_inverse hn hFs hDerivative
  have hF0 : F (p,a,a) = kernel b f a p := hDiag a p
  rw [hF0] at hM hM0 hSolve
  refine ⟨momentum,hM,hM0,?_⟩
  filter_upwards [hSolve] with z hz
  exact (hIntegral (z.2.1,z.2.2,momentum z)).trans (congrArg (fun q : ℝ => (z.2.2-z.2.1)*q) hz)

open Filter Function MeasureTheory Metric Set
open scoped Interval Topology


abbrev ConnectorInput := ℝ × (ℝ × ℝ)

private def asEndpoints (z : ConnectorInput) : ℝ × ℝ × ℝ :=
  (z.2.1, z.2.2, z.2.2+z.1)

private noncomputable def slopeDifference (b c : ℝ) (f g : ℝ → ℝ)
    (u a p q : ℝ) : ℝ := kernel b f (a+u) p - kernel c g (a+u) q

/-- Two regular latitude charts with the same normalized azimuth give an exact
difference of frame integrals with a smooth cubic coefficient. -/
private theorem matched_latitude_connector_cubic
    {b c a p q : ℝ} {f g : ℝ → ℝ} {n : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f a) (hg : 0 < g a)
    (hp : p^2 < (f a)^2) (hq : q^2 < (g a)^2)
    (hF : ContDiffAt ℝ (n+1 : ℕ) f a) (hG : ContDiffAt ℝ (n+1 : ℕ) g a)
    (hSlope : kernel b f a p = kernel c g a q) :
    let z₀ : ConnectorInput := (0,kernel b f a p,a)
    ∃ M N C : ConnectorInput → ℝ,
      ContDiffAt ℝ (n+1 : ℕ) M z₀ ∧ ContDiffAt ℝ (n+1 : ℕ) N z₀ ∧
      ContDiffAt ℝ n C z₀ ∧ M z₀ = p ∧ N z₀ = q ∧
      C z₀ = Real.cos a * deriv (fun u => slopeDifference b c f g u a p q) 0 / 12 ∧
      ∀ᶠ z in 𝓝 z₀,
        (∫ t in z.2.2..z.2.2+z.1, kernel b f t (M z)) = z.1*z.2.1 ∧
        (∫ t in z.2.2..z.2.2+z.1, kernel c g t (N z)) = z.1*z.2.1 ∧
        (∫ t in z.2.2..z.2.2+z.1, Real.sin t *
          (kernel b f t (M z)-kernel c g t (N z))) = z.1^3 * C z := by
  let z₀ : ConnectorInput := (0,kernel b f a p,a)
  have hn : 0 < n+1 := Nat.succ_pos _
  obtain ⟨M,hM,hM0,hMmatch⟩ := momentum_chart hn hb hf hp hF
  obtain ⟨N,hN,hN0,hNmatch⟩ := momentum_chart hn hc hg hq hG
  rw [← hSlope] at hN hN0 hNmatch
  have hE : ContDiffAt ℝ (n+1 : ℕ) asEndpoints z₀ := by unfold asEndpoints; fun_prop
  have hE0 : asEndpoints z₀ = (kernel b f a p,a,a) := by simp [asEndpoints,z₀]
  have hMs : ContDiffAt ℝ (n+1 : ℕ) (M ∘ asEndpoints) z₀ :=
    (hE0.symm ▸ hM).comp z₀ hE
  have hNs : ContDiffAt ℝ (n+1 : ℕ) (N ∘ asEndpoints) z₀ :=
    (hE0.symm ▸ hN).comp z₀ hE
  let params : ℝ × ℝ × ℝ := (a,p,q)
  let W (v : ℝ × (ℝ × ℝ × ℝ)) := Real.sin (v.2.1+v.1)
  let D (v : ℝ × (ℝ × ℝ × ℝ)) := slopeDifference b c f g v.1 v.2.1 v.2.2.1 v.2.2.2
  have hW : ContDiffAt ℝ (n+1 : ℕ) W (0,params) := by unfold W; fun_prop
  have hD : ContDiffAt ℝ (n+1 : ℕ) D (0,params) := by
    let L (v : ℝ × (ℝ × ℝ × ℝ)) := (v.2.1+v.1,v.2.2.1)
    let R (v : ℝ × (ℝ × ℝ × ℝ)) := (v.2.1+v.1,v.2.2.2)
    have hL : ContDiffAt ℝ (n+1 : ℕ) L (0,params) := by unfold L; fun_prop
    have hR : ContDiffAt ℝ (n+1 : ℕ) R (0,params) := by unfold R; fun_prop
    have hL0 : L (0,params) = (a,p) := by simp [L,params]
    have hR0 : R (0,params) = (a,q) := by simp [R,params]
    have hA : ContDiffAt ℝ (n+1 : ℕ) (uncurry (kernel b f)) (L (0,params)) :=
      hL0.symm ▸ kernel_contDiffAt hF hf hp
    have hB : ContDiffAt ℝ (n+1 : ℕ) (uncurry (kernel c g)) (R (0,params)) :=
      hR0.symm ▸ kernel_contDiffAt hG hg hq
    exact (hA.comp _ hL).sub (hB.comp _ hR)
  obtain ⟨J,hJ,hJ0,hCubic⟩ := smooth_connector_cubic_moment hW hD
  let lift (z : ConnectorInput) := (z.1,z.2.2,M (asEndpoints z),N (asEndpoints z))
  have hLift : ContDiffAt ℝ n lift z₀ :=
    contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk
      ((hMs.of_le (by exact_mod_cast Nat.le_succ n)).prodMk
        (hNs.of_le (by exact_mod_cast Nat.le_succ n))))
  have hLift0 : lift z₀ = (0,params) := by simp [lift,z₀,asEndpoints,params,hM0,hN0]
  have hET := hE.continuousAt.tendsto
  rw [hE0] at hET
  have hLiftT := hLift.continuousAt.tendsto
  rw [hLift0] at hLiftT
  refine ⟨M ∘ asEndpoints,N ∘ asEndpoints,J ∘ lift,hMs,hNs,
    (hLift0.symm ▸ hJ).comp _ hLift,?_,?_,?_,?_⟩
  · change M (asEndpoints z₀) = p
    rwa [hE0]
  · change N (asEndpoints z₀) = q
    rwa [hE0]
  · change J (lift z₀) = _
    rw [hLift0,hJ0]
    have hSin : deriv (fun u => W (u,params)) 0 = Real.cos a := by
      have hA := (Real.hasDerivAt_sin a).scomp_of_eq 0
        ((hasDerivAt_id (0:ℝ)).const_add a) (by simp)
      simpa [W,params,Function.comp_def] using hA.deriv
    rw [hSin]
  · have hMker := kernel_contDiffAt (b := b) hF hf hp
    have hNker := kernel_contDiffAt (b := c) hG hg hq
    obtain ⟨rM,hRM,hLocalM⟩ := Metric.eventually_nhds_iff.mp (hMker.eventually (by simp))
    obtain ⟨rN,hRN,hLocalN⟩ := Metric.eventually_nhds_iff.mp (hNker.eventually (by simp))
    let r := min rM rN
    have hR : 0 < r := lt_min hRM hRN
    filter_upwards [hET.eventually hMmatch,hET.eventually hNmatch,hLiftT.eventually hCubic,
      hLiftT.eventually (Metric.ball_mem_nhds (0,params) (half_pos hR))] with z hMz hNz hJz hNear
    simp only [asEndpoints,add_sub_cancel_left] at hMz hNz
    refine ⟨hMz,hNz,?_⟩
    have hChange (F : ℝ → ℝ) :
        (∫ t in z.2.2..z.2.2+z.1, F t) = z.1 * ∫ t in (0:ℝ)..1, F (z.2.2+t*z.1) := by
      have hShift := (intervalIntegral.integral_comp_add_right (a := (0:ℝ))
        (b := z.1) F z.2.2).symm
      rw [zero_add,add_comm z.1 z.2.2] at hShift
      rw [hShift]
      simpa only [zero_mul,one_mul,smul_eq_mul,add_comm] using
        (intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
          (f := fun t => F (t+z.2.2)) z.1).symm
    have hFirst := (hChange (fun t => kernel b f t (M (asEndpoints z)))).symm.trans hMz
    have hSecond := (hChange (fun t => kernel c g t (N (asEndpoints z)))).symm.trans hNz
    rw [hChange]
    by_cases hz : z.1 = 0
    · simp [hz]
    have hL : |z.1| < r/2 ∧ |z.2.2-a| < r/2 ∧
        |M (asEndpoints z)-p| < r/2 ∧ |N (asEndpoints z)-q| < r/2 := by
      simpa only [lift,params,Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] using hNear
    have hLat (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |z.2.2+t*z.1-a| < r := by
      rw [show z.2.2+t*z.1-a = (z.2.2-a)+t*z.1 by ring]
      apply (abs_add_le _ _).trans_lt
      rw [abs_mul, abs_of_nonneg ht.1]
      have h := mul_le_of_le_one_left (abs_nonneg z.1) ht.2
      linarith [hL.1,hL.2.1]
    have hMInt : IntervalIntegrable (fun t => kernel b f (z.2.2+t*z.1) (M (asEndpoints z))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      intro t ht
      have hHere : dist (z.2.2+t*z.1,M (asEndpoints z)) (a,p) < rM := by
        rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
        exact ⟨(hLat t ht).trans_le (min_le_left _ _),
          hL.2.2.1.trans (by dsimp [r]; linarith [min_le_left rM rN])⟩
      exact (ContinuousAt.comp (f := fun s : ℝ => (z.2.2+s*z.1,M (asEndpoints z)))
        (hLocalM hHere).continuousAt (by fun_prop)).continuousWithinAt
    have hNInt : IntervalIntegrable (fun t => kernel c g (z.2.2+t*z.1) (N (asEndpoints z))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
      intro t ht
      have hHere : dist (z.2.2+t*z.1,N (asEndpoints z)) (a,q) < rN := by
        rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
        exact ⟨(hLat t ht).trans_le (min_le_right _ _),
          hL.2.2.2.trans (by dsimp [r]; linarith [min_le_right rM rN])⟩
      exact (ContinuousAt.comp (f := fun s : ℝ => (z.2.2+s*z.1,N (asEndpoints z)))
        (hLocalN hHere).continuousAt (by fun_prop)).continuousWithinAt
    have hMatch : (∫ t in (0:ℝ)..1, D (t*z.1,(lift z).2)) = 0 := by
      change (∫ t in (0:ℝ)..1, kernel b f (z.2.2+t*z.1) (M (asEndpoints z)) -
        kernel c g (z.2.2+t*z.1) (N (asEndpoints z))) = 0
      rw [intervalIntegral.integral_sub hMInt hNInt]
      exact sub_eq_zero.mpr (mul_left_cancel₀ hz (hFirst.trans hSecond.symm))
    exact hJz hMatch

private noncomputable def azimuthSlope (b p r : ℝ) : ℝ :=
  b*p/(r*Real.sqrt (r^2-p^2))

/-- Latitude derivative of the azimuth slope in a warped metric with constant
meridional scale and fixed signed momentum. -/
private theorem azimuth_slope_latitude_derivative {f : ℝ → ℝ} {a u b p : ℝ}
    (hf : HasDerivAt f u a) (hb : b ≠ 0) (hr : 0 < f a) (hp : p^2 < f a^2) :
    HasDerivAt (fun z => azimuthSlope b p (f z))
      (-azimuthSlope b p (f a) * (u/f a) *
        (2 + (f a)^2 * (azimuthSlope b p (f a))^2 / b^2)) a := by
  let r := f a
  let h := Real.sqrt (r^2-p^2)
  have hh : 0 < h := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have hh2 : h^2 = r^2-p^2 := Real.sq_sqrt (sub_nonneg.mpr hp.le)
  have hSquare : HasDerivAt (fun x => f x ^ 2 - p^2) (2*r*u) a := by
    simpa only [Nat.cast_ofNat,show (2 : ℕ)-1=1 by decide,pow_one,sub_zero,r] using
      HasDerivAt.fun_sub (hf.fun_pow 2) (hasDerivAt_const a (p^2))
  have hRoot := hSquare.sqrt (sub_pos.mpr hp).ne'
  have hD := hf.fun_mul hRoot
  have hDiv := (hasDerivAt_const a (b*p)).fun_div hD (mul_pos hr hh).ne'
  convert hDiv using 1
  · rfl
  change -(b*p/(r*h))*(u/r)*(2+r^2*(b*p/(r*h))^2/b^2) =
    (0*(r*h)-(b*p)*(u*h+r*(2*r*u/(2*h))))/(r*h)^2
  have hr0 : r ≠ 0 := hr.ne'
  have hDnorm : u*h + r*(2*r*u/(2*h)) = u*(2*h^2+p^2)/h := by
    field_simp [hh.ne']
    linear_combination -u * hh2
  rw [hDnorm]
  field_simp [hb,hr0,hh.ne']
  ring

open Filter Set
open scoped Interval Topology


noncomputable def warpedRadius (b : ℝ) (a : ℝ) : ℝ := b * Real.cos a - 1/2

private theorem warped_round_slope_contrast {b a p q : ℝ} (hb : 0 < b)
    (hf : 0 < warpedRadius b a) (hp : p^2 < (warpedRadius b a)^2)
    (hq : q^2 < (Real.cos a)^2)
    (hSlope : kernel b (warpedRadius b) a p = kernel 1 Real.cos a q) :
    let m := kernel b (warpedRadius b) a p
    deriv (fun u => slopeDifference b 1 (warpedRadius b) Real.cos u a p q) 0 =
      m * Real.sin a * (1 / (warpedRadius b a * Real.cos a) - m^2 / (2*b)) := by
  let f := warpedRadius b a
  let c := Real.cos a
  let m := kernel b (warpedRadius b) a p
  have hc : 0 < c := by
    have h : 0 < b*c := by unfold warpedRadius at hf; linarith
    exact pos_of_mul_pos_right h hb.le
  have hF : HasDerivAt (warpedRadius b) (-b * Real.sin a) a := by
    unfold warpedRadius
    simpa only [mul_neg, neg_mul, sub_zero] using
      (((Real.hasDerivAt_cos a).const_mul b).fun_sub (hasDerivAt_const a (1/2 : ℝ)))
  have hPhys : HasDerivAt (fun s => kernel b (warpedRadius b) s p)
      (-m * ((-b * Real.sin a)/f) * (2+f^2*m^2/b^2)) a :=
    azimuth_slope_latitude_derivative hF hb.ne' hf hp
  have hRound : HasDerivAt (fun s => kernel 1 Real.cos s q)
      (-m * (-Real.sin a/c) * (2+c^2*m^2)) a := by
    have h := azimuth_slope_latitude_derivative
      (p := q) (Real.hasDerivAt_cos a) (by norm_num : (1:ℝ) ≠ 0) hc hq
    change HasDerivAt (fun s => kernel 1 Real.cos s q)
      (-(kernel 1 Real.cos a q) * (-Real.sin a/c) *
        (2+c^2*(kernel 1 Real.cos a q)^2/1^2)) a at h
    rw [← hSlope] at h
    simpa [m] using h
  have hTime : HasDerivAt (fun u : ℝ => a+u) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add a
  have hDer := (hPhys.fun_sub hRound).scomp_of_eq 0 hTime (by simp)
  change deriv (fun u => slopeDifference b 1 (warpedRadius b) Real.cos u a p q) 0 =
    m * Real.sin a * (1 / (f*c) - m^2 / (2*b))
  rw [show (fun u => slopeDifference b 1 (warpedRadius b) Real.cos u a p q) =
    (fun y => kernel b (warpedRadius b) y p - kernel 1 Real.cos y q) ∘ (fun u => a+u) from rfl]
  rw [hDer.deriv, one_smul]
  calc
    _ = m*Real.sin a*((b/f)*(2+f^2*m^2/b^2)-(1/c)*(2+c^2*m^2)) := by ring
    _ = _ := equal_slope_latitude_derivative_contrast hb.ne' hc.ne' hf.ne' rfl


/-- Every finite signed azimuth slope has a regular momentum in the angular chart. -/
private theorem exists_regular_momentum_for_azimuth {b a m : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hf : 0 < f a) :
    ∃ p, p^2 < (f a)^2 ∧ kernel b f a p = m := by
  let r := f a
  let K := Real.sqrt (b^2+(m*r)^2)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hKsq : K^2 = b^2+(m*r)^2 := Real.sq_sqrt (by positivity)
  let p := m*r^2/K
  have hB : r^2-p^2 = (b*r/K)^2 := by
    dsimp [p]
    field_simp [hK.ne']
    linear_combination r^2*hKsq
  have hRad : 0 < b*r/K := div_pos (mul_pos hb hf) hK
  refine ⟨p,sub_pos.mp (hB ▸ sq_pos_of_pos hRad),?_⟩
  change b*p/(r*Real.sqrt (r^2-p^2)) = m
  rw [hB,Real.sqrt_sq_eq_abs,abs_of_pos hRad]
  dsimp [p]
  field_simp [hK.ne',show r ≠ 0 from hf.ne',hb.ne']


/-- The cubic coefficient cannot vanish off the waist in the connector range of
meridional fractions when the calibrated angular radius is at most one. -/
theorem warped_round_coefficient_ne_zero {b a p : ℝ}
    (hb : 0 < b) (hf : 0 < warpedRadius b a) (hp : p^2 < (warpedRadius b a)^2)
    (hSin : Real.sin a ≠ 0) (hCurv : b*Real.cos a ≤ 1)
    (hAngle : (warpedRadius b a)^2 < 2*p^2) :
    let m := kernel b (warpedRadius b) a p
    Real.cos a * (m*Real.sin a*(1/(warpedRadius b a*Real.cos a)-m^2/(2*b))) / 12 ≠ 0 := by
  let f := warpedRadius b a
  let c := Real.cos a
  let m := kernel b (warpedRadius b) a p
  have hc : 0 < c := by
    have h : 0 < b*c := by unfold warpedRadius at hf; linarith
    exact pos_of_mul_pos_right h hb.le
  have hGap : 0 < f^2-p^2 := sub_pos.mpr hp
  have hR : 0 < Real.sqrt (f^2-p^2) := Real.sqrt_pos.mpr hGap
  have hP : p ≠ 0 := by
    intro h
    rw [h] at hAngle
    nlinarith [sq_nonneg f]
  have hm : m ≠ 0 := div_ne_zero (mul_ne_zero hb.ne' hP) (mul_ne_zero hf.ne' hR.ne')
  have hSquare : m^2 = b^2*p^2/(f^2*(f^2-p^2)) := by
    change (b*p/(f*Real.sqrt (f^2-p^2)))^2 = _
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hGap.le]
  have hRadius : 2*f ≤ b*c := by dsimp [f,c,warpedRadius]; linarith
  have hMoment : (2*f)*(f^2-p^2) < (b*c)*p^2 := calc
    _ ≤ (b*c)*(f^2-p^2) := mul_le_mul_of_nonneg_right hRadius hGap.le
    _ < (b*c)*p^2 := mul_lt_mul_of_pos_left (by linarith) (mul_pos hb hc)
  have hBracket : 1/(f*c) < m^2/(2*b) := by
    rw [hSquare, div_div]
    apply (div_lt_div_iff₀ (mul_pos hf hc) (by positivity)).mpr
    have hScaled := mul_lt_mul_of_pos_left hMoment (mul_pos hb hf)
    convert hScaled using 1 <;> ring
  exact div_ne_zero (mul_ne_zero hc.ne'
    (mul_ne_zero (mul_ne_zero hm hSin) (sub_ne_zero.mpr hBracket.ne))) (by norm_num)


/-- For common latitude endpoints and signed average azimuth, the physical and
round frame integrals differ by the cube of the latitude span times a jointly
smooth, nonvanishing factor in the oblique connector range. -/
theorem warped_round_connector_cubic {b a p : ℝ} {n : ℕ}
    (hb : 0 < b) (hf : 0 < warpedRadius b a) (hp : p^2 < (warpedRadius b a)^2)
    (hSin : Real.sin a ≠ 0) (hCurv : b*Real.cos a ≤ 1)
    (hAngle : (warpedRadius b a)^2 < 2*p^2) :
    let m := kernel b (warpedRadius b) a p
    let z₀ : ConnectorInput := (0,m,a)
    ∃ M N C : ConnectorInput → ℝ,
      ContDiffAt ℝ (n+1 : ℕ) M z₀ ∧ ContDiffAt ℝ (n+1 : ℕ) N z₀ ∧
      ContDiffAt ℝ n C z₀ ∧ M z₀ = p ∧
      C z₀ = Real.cos a * (m*Real.sin a*(1/(warpedRadius b a*Real.cos a)-m^2/(2*b))) / 12 ∧
      ∀ᶠ z in 𝓝 z₀,
        (∫ t in z.2.2..z.2.2+z.1, kernel b (warpedRadius b) t (M z)) = z.1*z.2.1 ∧
        (∫ t in z.2.2..z.2.2+z.1, kernel 1 Real.cos t (N z)) = z.1*z.2.1 ∧
        (∫ t in z.2.2..z.2.2+z.1, Real.sin t *
          (kernel b (warpedRadius b) t (M z)-kernel 1 Real.cos t (N z))) = z.1^3 * C z ∧
        C z ≠ 0 := by
  have hc : 0 < Real.cos a := by
    have h : 0 < b*Real.cos a := by unfold warpedRadius at hf; linarith
    exact pos_of_mul_pos_right h hb.le
  obtain ⟨q,hq,hSlope⟩ := exists_regular_momentum_for_azimuth (b := (1:ℝ)) (by norm_num) hc
    (m := kernel b (warpedRadius b) a p)
  have hF : ContDiffAt ℝ (n+1 : ℕ) (warpedRadius b) a := by unfold warpedRadius; fun_prop
  have hG : ContDiffAt ℝ (n+1 : ℕ) Real.cos a := by fun_prop
  obtain ⟨M,N,C,hM,hN,hC,hM0,_,hC0,hMatched⟩ :=
    matched_latitude_connector_cubic hb (by norm_num) hf hc hp hq hF hG hSlope.symm
  rw [warped_round_slope_contrast hb hf hp hq hSlope.symm] at hC0
  have hC0ne : C (0,kernel b (warpedRadius b) a p,a) ≠ 0 := by
    rw [hC0]
    exact warped_round_coefficient_ne_zero hb hf hp hSin hCurv hAngle
  have hCne := hC.continuousAt.eventually_ne hC0ne
  refine ⟨M,N,C,hM,hN,hC,hM0,hC0,?_⟩
  filter_upwards [hMatched,hCne] with z hz hNz
  exact ⟨hz.1,hz.2.1,hz.2.2,hNz⟩

/-- An observed latitude slope above the threshold for equal radial and angular
components determines a regular momentum on the connector branch. -/
theorem momentum_in_connector_range {b a m : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hf : 0 < f a) (hm : (b/f a)^2 < m^2) :
    ∃ p, kernel b f a p = m ∧ p^2 < (f a)^2 ∧ (f a)^2 < 2*p^2 := by
  obtain ⟨p,hp,hEq⟩ := exists_regular_momentum_for_azimuth (m := m) hb hf
  refine ⟨p,hEq,hp,?_⟩
  let r := f a
  have hGap : 0 < r^2-p^2 := sub_pos.mpr hp
  have hSquare : m^2 = b^2*p^2/(r^2*(r^2-p^2)) := by
    rw [← hEq]
    change (b*p/(r*Real.sqrt (r^2-p^2)))^2 = _
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hGap.le]
  have hb2 : 0 < b^2 := sq_pos_of_pos hb
  have hr2 : 0 < r^2 := sq_pos_of_pos hf
  change (b/r)^2 < m^2 at hm
  rw [hSquare,div_pow] at hm
  have hCross := (div_lt_div_iff₀ hr2 (mul_pos hr2 hGap)).mp hm
  have hCancel : b^2 * r^2 * (r^2-p^2) < b^2 * r^2 * p^2 := by
    nlinarith only [hCross]
  have hStrict := (mul_lt_mul_iff_right₀ (mul_pos hb2 hr2)).mp hCancel
  linarith

end D5.S3.Geometry.Clairaut
