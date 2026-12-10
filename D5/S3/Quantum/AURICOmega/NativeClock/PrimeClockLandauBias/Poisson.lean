/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias/Poisson
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fourier and Poisson integrals for the eight octant bins. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Fourier
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fourier and Poisson integrals for the eight octant bins. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive

private noncomputable def cross (r t : ℝ) : ℝ := r * Real.sin (2*t)

private noncomputable def horizontal (r t : ℝ) : ℝ := 1-r*Real.cos (2*t)

noncomputable def primitive (r t : ℝ) : ℝ := t + Real.arctan (cross r t / horizontal r t)

noncomputable def poisson (r t : ℝ) : ℝ := (1-r^2)/(1-2*r*Real.cos (2*t)+r^2)

private theorem horizontal_positive {r t : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    0 < horizontal r t := by
  unfold horizontal
  have bound := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*t)) r0
  linarith

/-- The Poisson kernel on the half-circle has an elementary antiderivative smooth at
all bin boundaries. The argument doubles the half-angle. -/
theorem hasDerivAt_primitive {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (t : ℝ) :
    HasDerivAt (primitive r) (poisson r t) t := by
  have scale : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have sn : HasDerivAt (fun x => r * Real.sin (2*x)) (2*r*Real.cos (2*t)) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (scale.sin.const_mul r)
  have cs : HasDerivAt (fun x => 1-r*Real.cos (2*x)) (2*r*Real.sin (2*t)) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (scale.cos.const_mul r).const_sub 1
  have hp := horizontal_positive (t := t) r0 r1
  have hd := (hasDerivAt_id t).add ((sn.div cs hp.ne').arctan)
  change HasDerivAt (primitive r) _ t at hd
  convert hd using 1
  let s := Real.sin (2*t)
  let c := Real.cos (2*t)
  have trig : s^2+c^2=1 := Real.sin_sq_add_cos_sq _
  change (1-r^2)/(1-2*r*c+r^2) =
    1+1/(1+(r*s/(1-r*c))^2)*((2*r*c*(1-r*c)-r*s*(2*r*s))/(1-r*c)^2)
  have hc : 0 < 1-r*c := hp
  have hden : 1-2*r*c+r^2 = (1-r*c)^2+(r*s)^2 := by nlinarith [congrArg (fun x : ℝ => r^2*x) trig]
  have hn : 1-2*r*c+r^2 ≠ 0 := by rw [hden]; positivity
  have ratio : (1-r*c)^2 * (1+(r*s/(1-r*c))^2) = 1-2*r*c+r^2 := by
    rw [hden]
    field_simp [hc.ne']
  rw [one_div_mul_eq_div, div_div, ratio]
  apply (div_eq_iff hn).2
  rw [add_mul, one_mul, div_mul_cancel₀ _ hn]
  linear_combination (2*r^2) * trig


theorem integral_poisson {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (a b : ℝ) :
    (∫ t in a..b, poisson r t) = primitive r b - primitive r a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_primitive r0 r1 t)
  apply Continuous.intervalIntegrable
  unfold poisson
  have continuousMass : Continuous (fun t : ℝ => 1-2*r*Real.cos (2*t)+r^2) := by fun_prop
  refine continuous_const.div continuousMass fun t => ?_
  have pos := horizontal_positive (t:=t) r0 r1
  have norm : 1-2*r*Real.cos (2*t)+r^2 =
      (1-r*Real.cos (2*t))^2+(r*Real.sin (2*t))^2 := by
    linear_combination -(r^2) * Real.sin_sq_add_cos_sq (2*t)
  rw [norm]
  have hx : 0 < 1-r*Real.cos (2*t) := pos
  positivity

theorem primitive_eq_arctan {r t : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (ht : t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)) :
    primitive r t = Real.arctan (((1+r)/(1-r)) * Real.tan t) := by
  let c := Real.cos t
  let s := Real.sin t
  let d := 1-r*Real.cos (2*t)
  have d0 : 0 < d := horizontal_positive (t:=t) r0 r1
  have c0 : 0 < c := Real.cos_pos_of_mem_Ioo ht
  have rd : 0 < 1-r := by linarith
  have trig : s^2+c^2=1 := Real.sin_sq_add_cos_sq t
  have den : d = 1-r+2*r*s^2 := by
    unfold d
    rw [Real.cos_two_mul]
    linear_combination -2*r*trig
  have q : cross r t / horizontal r t = r*(2*s*c)/d := by
    unfold cross horizontal
    rw [Real.sin_two_mul]
  have z : Real.tan t * (r*(2*s*c)/d) = 2*r*s^2/d := by
    rw [Real.tan_eq_sin_div_cos]
    change s/c*(r*(2*s*c)/d) = _
    field_simp [c0.ne',d0.ne']
    <;> ring
  have below : Real.tan t * (r*(2*s*c)/d) < 1 := by
    rw [z, div_lt_one d0, den]
    linarith
  unfold primitive
  rw [q]
  nth_rewrite 1 [← Real.arctan_tan ht.1 ht.2]
  rw [Real.arctan_add below]
  congr 1
  have aux : 1 - 2*r*s^2/d = (1-r)/d := by
    apply (eq_div_iff d0.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ d0.ne', den]
    ring
  rw [show 1-Real.tan t*(r*(2*s*c)/d) = (1-r)/d by rw [z,aux],
    Real.tan_eq_sin_div_cos]
  change (s/c+r*(2*s*c)/d)/((1-r)/d) = ((1+r)/(1-r))*(s/c)
  rw [div_div_eq_mul_div]
  field_simp [c0.ne',d0.ne',rd.ne']
  rw [den]
  linear_combination (2*r*s) * trig

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonSeries

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive

private noncomputable def z (r t : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp (((2*t : ℝ) : ℂ) * Complex.I)

private theorem z_norm (r t : ℝ) (r0 : 0 ≤ r) : ‖z r t‖ = r := by
  rw [z, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg r0, mul_one]

private theorem z_power_re (r t : ℝ) (n : ℕ) :
    (z r t ^ n).re = r^n * Real.cos (2*t*n) := by
  rw [z, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
  rw [show (n : ℂ) * (((2*t : ℝ) : ℂ) * Complex.I) =
      (((2*t*n : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_zero, add_zero,
    Real.exp_zero, one_mul]

private theorem inverse_re (r t : ℝ) :
    ((1-z r t)⁻¹).re = (1-r*Real.cos (2*t))/(1-2*r*Real.cos (2*t)+r^2) := by
  rw [← one_div, Complex.div_re]
  simp only [Complex.one_re, one_mul, Complex.one_im, zero_mul, zero_div, add_zero]
  have hre : (z r t).re = r*Real.cos (2*t) := by
    simpa using z_power_re r t 1
  have him : (z r t).im = r*Real.sin (2*t) := by
    simp [z, Complex.mul_im, Complex.exp_im]
  simp only [Complex.sub_re, hre]
  congr 1
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hre, him, zero_sub]
  linear_combination (r^2) * Real.sin_sq_add_cos_sq (2*t)

theorem poisson_geometric {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (t : ℝ) :
    poisson r t = 1 + 2 * ∑' k : ℕ, r^(k+1) * Real.cos (2*t*(k+1)) := by
  have hs := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one
    (show ‖z r t‖ < 1 by rwa [z_norm r t r0]))
  have ht := hs.summable.sum_add_tsum_nat_add 1
  rw [hs.tsum_eq] at ht
  simp only [z_power_re, Finset.sum_range_one, pow_zero, Nat.cast_zero, mul_zero, Real.cos_zero,
    one_mul, Nat.cast_add, Nat.cast_one] at ht
  rw [inverse_re] at ht
  unfold poisson
  have d : 0 < 1-2*r*Real.cos (2*t)+r^2 := by
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*t)) r0
    nlinarith [sq_pos_of_ne_zero (show 1-r ≠ 0 by linarith)]
  apply (div_eq_iff d.ne').2
  have ident := (eq_div_iff d.ne').1 ht
  nlinarith


open MeasureTheory Set

/-- Integrating the kernel over one bin gives the same geometrically weighted cosine
series as first integrating each of its Fourier modes. -/
theorem integrated_geometric {r a b : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (ab : a ≤ b) :
    (∫ t in a..b, poisson r t) = (b-a) + 2 *
      ∑' k : ℕ, r^(k+1) * (∫ t in a..b, Real.cos (2*t*(k+1))) := by
  let μ := volume.restrict (Ioc a b)
  let wave (k : ℕ) (t : ℝ) := r^(k+1) * Real.cos (2*t*(k+1))
  have normBound (k : ℕ) (t : ℝ) : ‖wave k t‖ ≤ r^(k+1) := by
    change ‖r^(k+1) * Real.cos (2*t*(k+1))‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg r0 _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*t*(k+1))) (pow_nonneg r0 _)
  have integrable (k : ℕ) : Integrable (wave k) μ := by
    have ct : Continuous (wave k) := by unfold wave; fun_prop
    exact (ct.intervalIntegrable a b).1
  let L := μ.real univ
  have L0 : 0 ≤ L := measureReal_nonneg
  have bounds (k : ℕ) :
      (∫ t, ‖wave k t‖ ∂μ) ≤ r^(k+1)*L := by
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ:=μ)
      (f := fun t => ‖wave k t‖)
      (Filter.Eventually.of_forall fun t => by simpa using normBound k t)
    exact (le_abs_self _).trans h
  have geo : Summable (fun k : ℕ => r^(k+1)*L) := by
    have hs := summable_geometric_of_norm_lt_one (show ‖r‖ < 1 by
      rwa [Real.norm_eq_abs, abs_of_nonneg r0])
    simpa only [pow_succ, mul_assoc] using hs.mul_right (r*L)
  have sums := integral_tsum_of_summable_integral_norm integrable
    (geo.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) bounds)
  rw [intervalIntegral.integral_of_le ab]
  change (∫ t, poisson r t ∂μ) = _
  have eq : (fun t => poisson r t) = fun t => 1 + 2*(∑' k, wave k t) :=
    funext (poisson_geometric r0 r1)
  have continuousPoisson : Continuous (poisson r) := by
    unfold poisson
    have cw : Continuous (fun t : ℝ => 1-2*r*Real.cos (2*t)+r^2) := by fun_prop
    refine continuous_const.div cw fun t => ?_
    have upper := mul_le_mul_of_nonneg_left (Real.cos_le_one (2*t)) r0
    have pos : 0 < 1-2*r*Real.cos (2*t)+r^2 := by
      nlinarith [sq_pos_of_ne_zero (show 1-r ≠ 0 by linarith)]
    exact pos.ne'
  have sumContinuous : Continuous (fun t => 2*(∑' k, wave k t)) := by
    have ident : (fun t => 2*(∑' k, wave k t)) = fun t => poisson r t - 1 := by
      funext t
      rw [poisson_geometric r0 r1]
      dsimp [wave]
      ring
    rw [ident]
    exact continuousPoisson.sub continuous_const
  rw [eq, integral_add (integrable_const _) (sumContinuous.intervalIntegrable a b).1,
    integral_const_mul, ← sums]
  simp only [wave, integral_const_mul, intervalIntegral.integral_of_le ab, integral_const,
    smul_eq_mul, mul_one]
  change μ.real univ + _ = _
  simp [μ, ab]
  all_goals exact ab

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonSeries

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantFourier

open Filter D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonSeries
open scoped Topology

noncomputable def edge (j : ℕ) : ℝ := j * Real.pi / 8

/-- Real part of the Fourier coefficient of the step function, using the first
half-angle coordinate both for the octant edges and the double-angle period. -/
noncomputable def cosineCoefficient (mask : Fin 8) (n : ℕ) : ℝ :=
  (∑ j : Fin 8, (walsh mask j : ℝ) *
    (∫ t in edge j.val..edge (j.val+1), Real.cos (2*t*n))) / Real.pi

private theorem edge_order (j : ℕ) : edge j ≤ edge (j+1) := by
  unfold edge
  push_cast
  nlinarith [Real.pi_pos]

private theorem cos_integral_bound (j n : ℕ) :
    |(∫ t in edge j..edge (j+1), Real.cos (2*t*n))| ≤ Real.pi/8 := by
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => Real.cos (2*t*n)) (a:=edge j) (b:=edge (j+1))
    (C:=1) (fun t _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (2*t*n))
  have width : edge (j+1)-edge j = Real.pi/8 := by
    unfold edge
    push_cast
    ring
  simpa only [Real.norm_eq_abs, width, abs_of_pos (show 0<Real.pi/8 by positivity), one_mul]
    using bound

private theorem abs_cosineCoefficient_le_one (mask : Fin 8) (n : ℕ) :
    |cosineCoefficient mask n| ≤ 1 := by
  have hpi := Real.pi_pos
  unfold cosineCoefficient
  rw [abs_div, abs_of_pos hpi]
  apply (div_le_one hpi).2
  calc
    _ ≤ ∑ j : Fin 8, |(walsh mask j : ℝ) *
        (∫ t in edge j.val..edge (j.val+1), Real.cos (2*t*n))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 8, (Real.pi/8) := by
      apply Finset.sum_le_sum
      intro j _
      have score : |(walsh mask j : ℝ)| = 1 := by
        rcases vals mask j with h | h <;> simp [h]
      rw [abs_mul,score,one_mul]
      exact cos_integral_bound j.val n
    _ = Real.pi := by norm_num; ring

/-- The zero-frequency coefficient of any nonconstant octant mask is zero. -/
theorem constant_mode (mask : Fin 8) (hm : mask ≠ 0) : cosineCoefficient mask 0 = 0 := by
  unfold cosineCoefficient
  simp only [Nat.cast_zero, mul_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]
  have width (j : ℕ) : edge (j+1)-edge j = Real.pi/8 := by
    unfold edge
    push_cast
    ring
  simp only [width, ← Finset.sum_mul]
  have count : (∑ j : Fin 8, (walsh mask j : ℝ)) = 0 := by
    exact_mod_cast nonconstant_zero_mean mask hm
  rw [count,zero_mul,zero_div]

/-- The powers of the inverse-square-root radius dominate the bin coefficients. -/
theorem summable_norm_cosineCoefficient {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (mask : Fin 8) :
    Summable (fun k : ℕ => ‖r^k * cosineCoefficient mask k‖) := by
  have geo := summable_geometric_of_norm_lt_one (show ‖r‖<1 by rwa [Real.norm_eq_abs, abs_of_nonneg r0])
  apply geo.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg r0 _)]
  exact (mul_le_mul_of_nonneg_left (abs_cosineCoefficient_le_one mask k) (pow_nonneg r0 k)).trans_eq
    (mul_one _)

/-- The Fejér-truncated height coefficients converge to their full Poisson
series. The bounds on the original step function supply a geometric majorant. -/
theorem fejer_cosine_bias {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (mask : Fin 8) :
    Tendsto (fun M : ℕ =>
      ∑ k ∈ Finset.range (M+1), multiplier M k * (r^k * cosineCoefficient mask k))
      atTop (𝓝 (∑' k : ℕ, r^k * cosineCoefficient mask k)) := by
  simpa only [smul_eq_mul] using
    tendsto_fejer_sum (fun k => r^k*cosineCoefficient mask k) (summable_norm_cosineCoefficient r0 r1 mask)


theorem rev_edge (j : Fin 8) :
    edge j.rev.val = Real.pi-edge (j.val+1) ∧
    edge (j.rev.val+1) = Real.pi-edge j.val := by
  have h : j.rev.val+j.val+1=8 := by rw [Fin.val_rev]; omega
  have hc : (j.rev.val : ℝ)+(j.val : ℝ)+1=8 := by exact_mod_cast h
  unfold edge
  push_cast
  constructor <;> linarith [congrArg (fun x : ℝ => x*Real.pi/8) hc]

private theorem cosine_bin_reflect (n : ℕ) (j : Fin 8) :
    (∫ t in edge j.rev.val..edge (j.rev.val+1), Real.cos (2*t*n)) =
      ∫ t in edge j.val..edge (j.val+1), Real.cos (2*t*n) := by
  rw [(rev_edge j).1, (rev_edge j).2, ← intervalIntegral.integral_comp_sub_left]
  congr 1
  funext t
  rw [show 2*(Real.pi-t)*(n:ℝ) = -(2*t*n-(n:ℝ)*(2*Real.pi)) by ring,
    Real.cos_neg, Real.cos_sub_nat_mul_two_pi]

/-- Odd Walsh shutters have no real Fourier coefficient, hence they have no marginal
height correction since the signed Landau coefficients are equal and real. -/
theorem odd_mask_cosine_zero (m : Fin 8) (odd : oddMask m = true) (n : ℕ) :
    cosineCoefficient m n = 0 := by
  let f (j : Fin 8) : ℝ := (walsh m j : ℝ) *
    (∫ t in edge j.val..edge (j.val+1), Real.cos (2*t*n))
  have coeff : (∑ j : Fin 8, f j.rev) = ∑ j, f j := Equiv.sum_comp Fin.revPerm f
  have negates (j : Fin 8) : f j.rev = -f j := by
    dsimp only [f]
    rw [cosine_bin_reflect, walsh_reflection, odd]
    simp only [ite_true, Int.cast_neg, neg_mul]
  rw [show cosineCoefficient m n = (∑ j, f j)/Real.pi from rfl]
  simp only [negates, Finset.sum_neg_distrib] at coeff
  rw [show (∑ j, f j)=0 by linarith, zero_div]


noncomputable def signedPoisson (r : ℝ) (m : Fin 8) : ℝ :=
  (∑ j : Fin 8, (walsh m j : ℝ) *
    (∫ t in edge j.val..edge (j.val+1), D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive.poisson r t)) / Real.pi

/-- Regrouping the geometrically summable bin Fourier coefficients evaluates the
ordered marginal series as the step-shutter integral against the Poisson kernel. -/
theorem signed_poisson_series {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (m : Fin 8) :
    signedPoisson r m = cosineCoefficient m 0 +
      2*(∑' k : ℕ, r^(k+1)*cosineCoefficient m (k+1)) := by
  let c (j : Fin 8) (k : ℕ) := (walsh m j : ℝ) *
    (r^(k+1) * (∫ t in edge j.val..edge (j.val+1), Real.cos (2*t*(k+1))))
  have sum_c (j : Fin 8) : Summable (c j) := by
    have geo := summable_geometric_of_norm_lt_one (show ‖r‖<1 by rwa
      [Real.norm_eq_abs, abs_of_nonneg r0])
    have major := geo.mul_right (r*(Real.pi/8))
    apply Summable.of_norm_bounded (g:=fun k : ℕ => r^(k+1)*(Real.pi/8))
    · simpa only [pow_succ,mul_assoc] using major
    · intro k
      have w : |(walsh m j : ℝ)| = 1 := by
        rcases vals m j with h|h <;> simp [h]
      dsimp only [c]
      simp only [norm_mul, Real.norm_eq_abs, w, one_mul, abs_of_nonneg (pow_nonneg r0 _)]
      simpa only [Nat.cast_add,Nat.cast_one] using
        mul_le_mul_of_nonneg_left (cos_integral_bound j.val (k+1)) (pow_nonneg r0 (k+1))
  have bin (j : Fin 8) :
      (walsh m j : ℝ)*(∫ t in edge j.val..edge (j.val+1), D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonPrimitive.poisson r t) =
      (walsh m j : ℝ)*(edge (j.val+1)-edge j.val) + 2*∑' k, c j k := by
    rw [integrated_geometric r0 r1 (edge_order j.val)]
    have move : (∑' k, c j k) = (walsh m j : ℝ) *
        (∑' k : ℕ, r^(k+1) * (∫ t in edge j.val..edge (j.val+1), Real.cos (2*t*(k+1)))) := by
      exact tsum_mul_left
    rw [move]
    ring
  have coeff0 : cosineCoefficient m 0 =
      (∑ j : Fin 8, (walsh m j : ℝ)*(edge (j.val+1)-edge j.val))/Real.pi := by
    simp [cosineCoefficient,intervalIntegral.integral_const]
  have sm (k : ℕ) : (∑ j, c j k)/Real.pi = r^(k+1)*cosineCoefficient m (k+1) := by
    unfold cosineCoefficient
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [c]
    rw [Nat.cast_add,Nat.cast_one]
    ring
  unfold signedPoisson
  simp_rw [bin]
  rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc, ← coeff0]
  rw [← Summable.tsum_finsetSum (fun j _ => sum_c j)]
  congr 1
  rw [← tsum_div_const]
  exact congrArg (fun x : ℝ => 2*x) (tsum_congr sm)

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantFourier

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters

open Filter D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantFourier D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier
open scoped Topology

/-- The sine coefficient in the half-angle variable on the same bins as the cosine factor. -/
noncomputable def sineCoefficient (mask : Fin 8) (n : ℕ) : ℝ :=
  (∑ j : Fin 8, (walsh mask j : ℝ) *
    (∫ t in edge j.val..edge (j.val+1), Real.sin (2*t*n))) / Real.pi

/-- Fourier coefficients of the bin character at signed nonzero harmonics. The
positive harmonic uses the negative exponential in its coefficient. -/
noncomputable def signedCoefficient (mask : Fin 8) (n : ℕ) (positive : Bool) : ℂ :=
  ⟨cosineCoefficient mask n,
    if positive then -sineCoefficient mask n else sineCoefficient mask n⟩

private theorem integral_bin_wave (a b : ℝ) (n : ℕ) (positive : Bool) :
    (∫ t in a..b, wave t (if positive then -(2 * (n : ℝ)) else 2 * (n : ℝ))) =
      ((∫ t in a..b, Real.cos (2*t*n) : ℝ) : ℂ) +
        ((if positive then -(∫ t in a..b, Real.sin (2*t*n))
          else ∫ t in a..b, Real.sin (2*t*n) : ℝ) : ℂ) * Complex.I := by
  have hcos : Continuous (fun t : ℝ => ((Real.cos (2*t*n) : ℝ) : ℂ)) := by fun_prop
  have hsin : Continuous (fun t : ℝ => ((Real.sin (2*t*n) : ℝ) : ℂ) * Complex.I) := by fun_prop
  have shape (t : ℝ) :
      wave t (if positive then -(2 * (n : ℝ)) else 2 * (n : ℝ)) =
        ((Real.cos (2*t*n) : ℝ) : ℂ) +
          ((if positive then -(Real.sin (2*t*n)) else Real.sin (2*t*n) : ℝ) : ℂ) * Complex.I := by
    unfold wave
    rw [mul_comm, Complex.exp_mul_I]
    cases positive <;> simp [mul_left_comm, mul_assoc, Complex.ofReal_mul, mul_neg]
  simp_rw [shape]
  cases positive
  · simp only [Bool.false_eq_true, ite_false]
    rw [intervalIntegral.integral_add (hcos.intervalIntegrable _ _) (hsin.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  · simp only [ite_true, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    rw [intervalIntegral.integral_sub (hcos.intervalIntegrable _ _) (hsin.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]

/-- The real and imaginary bin formulas are the normalized Fourier integral on
the period, expressed as the sum of the eight constant-character intervals. -/
theorem signedCoefficient_integral (mask : Fin 8) (n : ℕ) (positive : Bool) :
    signedCoefficient mask n positive =
      (∑ j : Fin 8, (walsh mask j : ℂ) *
        (∫ t in edge j.val..edge (j.val+1),
          wave t (if positive then -(2 * (n : ℝ)) else 2 * (n : ℝ)))) / (Real.pi : ℂ) := by
  simp_rw [integral_bin_wave]
  cases positive <;> apply Complex.ext
  all_goals simp [signedCoefficient, cosineCoefficient, sineCoefficient, Complex.div_re,
    Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
  all_goals (field_simp [Real.pi_ne_zero]; ring_nf)
  all_goals simp_rw [show ∀ t : ℝ, t * (n : ℝ) * 2 = (n : ℝ) * t * 2 from
    fun t => by ring]

theorem signed_pair (mask : Fin 8) (n : ℕ) :
    signedCoefficient mask n true + signedCoefficient mask n false =
      (↑(2 * cosineCoefficient mask n) : ℂ) := by
  apply Complex.ext
  · simp [signedCoefficient]; ring
  · simp [signedCoefficient]

private theorem sine_bin_reflect (n : ℕ) (j : Fin 8) :
    (∫ t in edge j.rev.val..edge (j.rev.val+1), Real.sin (2*t*n)) =
      -(∫ t in edge j.val..edge (j.val+1), Real.sin (2*t*n)) := by
  rw [(rev_edge j).1, (rev_edge j).2, ← intervalIntegral.integral_comp_sub_left,
    ← intervalIntegral.integral_neg]
  congr 1
  funext t
  rw [show 2*(Real.pi-t)*(n:ℝ) = -(2*t*n-(n:ℝ)*(2*Real.pi)) by ring,
    Real.sin_neg, Real.sin_sub_nat_mul_two_pi]

/-- Even masks have zero sine coefficient. -/
theorem even_mask_sine_zero (m : Fin 8) (even : oddMask m = false) (n : ℕ) :
    sineCoefficient m n = 0 := by
  let f (j : Fin 8) : ℝ := (walsh m j : ℝ) *
    (∫ t in edge j.val..edge (j.val+1), Real.sin (2*t*n))
  have reflected : (∑ j : Fin 8, f j.rev) = ∑ j, f j := Equiv.sum_comp Fin.revPerm f
  have reversal (j : Fin 8) : f j.rev = -f j := by
    dsimp only [f]
    rw [sine_bin_reflect, walsh_reflection, even]
    simp only [Bool.false_eq_true, ite_false, mul_neg]
  rw [show sineCoefficient m n = (∑ j, f j)/Real.pi from rfl]
  simp only [reversal, Finset.sum_neg_distrib] at reflected
  rw [show (∑ j, f j)=0 by linarith, zero_div]

/-- The mask determines how a signed coefficient changes under reversal. -/
theorem signedCoefficient_flip (m : Fin 8) (n : ℕ) (positive : Bool) :
    signedCoefficient m n (!positive) =
      (if oddMask m then -1 else 1) * signedCoefficient m n positive := by
  cases parity : oddMask m <;> cases positive
  all_goals apply Complex.ext
  all_goals simp [signedCoefficient, parity, even_mask_sine_zero, odd_mask_cosine_zero]

/-- Reversing the harmonic index conjugates its coefficient. -/
theorem signedCoefficient_conj (m : Fin 8) (n : ℕ) (positive : Bool) :
    signedCoefficient m n (!positive) = star (signedCoefficient m n positive) := by
  cases positive <;> apply Complex.ext <;> simp [signedCoefficient]

noncomputable def signedFrequency (base : ℝ) (n : ℕ) (positive : Bool) : ℝ :=
  if positive then n * base else -(n * base)

theorem signedFrequency_flip (base : ℝ) (n : ℕ) (positive : Bool) :
    signedFrequency base n (!positive) = -signedFrequency base n positive := by
  cases positive <;> simp [signedFrequency]

private theorem wave_conj (γ ω : ℝ) : star (wave γ ω) = wave γ (-ω) := by
  change (starRingEnd ℂ) (wave γ ω) = wave γ (-ω)
  unfold wave
  rw [← Complex.exp_conj]
  simp

private theorem wave_reflect (γ ω : ℝ) : wave (-γ) ω = wave γ (-ω) := by
  simp only [wave, neg_mul, mul_neg]

/-- The finite Fourier series of a nonconstant octant shutter, with
the positive and negative coefficients paired by harmonic magnitude. -/
noncomputable def finiteSeries (base : ℝ) (M : ℕ) (mask : Fin 8) (γ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range M, ∑ sign : Bool, (multiplier M (k+1) : ℂ) *
    signedCoefficient mask (k+1) sign * wave γ (signedFrequency base (k+1) sign)

theorem finiteSeries_reflect (base : ℝ) (M : ℕ) (mask : Fin 8) (γ : ℝ) :
    finiteSeries base M mask (-γ) =
      (if oddMask mask then -1 else 1) * finiteSeries base M mask γ := by
  unfold finiteSeries
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Fintype.sum_bool, wave_reflect]
  have neg := signedFrequency_flip base (n+1) true
  have pos := signedFrequency_flip base (n+1) false
  have negCoeff := signedCoefficient_flip mask (n+1) false
  have posCoeff := signedCoefficient_flip mask (n+1) true
  simp only [Bool.not_true, Bool.not_false] at neg pos negCoeff posCoeff
  rw [← neg, ← pos, negCoeff, posCoeff]
  cases oddMask mask <;> simp <;> ring

theorem finiteSeries_real (base : ℝ) (M : ℕ) (mask : Fin 8) (γ : ℝ) :
    star (finiteSeries base M mask γ) = finiteSeries base M mask γ := by
  change (starRingEnd ℂ) _ = _
  unfold finiteSeries
  simp only [map_sum, starRingEnd_apply, Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro n _
  simp only [star_add, star_mul, wave_conj]
  rw [show star (↑(multiplier M (n+1)) : ℂ) = ↑(multiplier M (n+1)) from Complex.conj_ofReal _]
  have neg := signedFrequency_flip base (n+1) true
  have pos := signedFrequency_flip base (n+1) false
  have negCoeff := signedCoefficient_conj mask (n+1) false
  have posCoeff := signedCoefficient_conj mask (n+1) true
  simp only [Bool.not_true, Bool.not_false] at neg pos negCoeff posCoeff
  rw [← neg, ← pos, ← posCoeff, ← negCoeff]
  ring

/-- The fixed-height limit after keeping harmonics through order M. Its expression
uses both signed coefficients and the common real multiplier for each pair. -/
noncomputable def landauPolynomial (scale r : ℝ) (mask : Fin 8) (M : ℕ) : ℂ :=
  ∑ j ∈ (Finset.range M) ×ˢ (Finset.univ : Finset Bool),
    (↑(multiplier M (j.1+1)) : ℂ) * signedCoefficient mask (j.1+1) j.2 *
      ↑(scale * r^(j.1+1))

theorem landauPolynomial_eq (scale r : ℝ) (mask : Fin 8) (hm : mask ≠ 0) (M : ℕ) :
    landauPolynomial scale r mask M = ↑(scale *
      (2 * ∑ n ∈ Finset.range (M+1),
        multiplier M n * (r^n * cosineCoefficient mask n))) := by
  unfold landauPolynomial
  rw [Finset.sum_product,
    Finset.sum_range_succ' (f := fun n => multiplier M n * (r^n * cosineCoefficient mask n)),
    constant_mode mask hm, mul_zero, mul_zero, add_zero]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Fintype.sum_bool]
  rw [show (↑(multiplier M (n + 1)) : ℂ) * signedCoefficient mask (n + 1) true *
      (↑scale * ↑r ^ (n + 1)) +
      ↑(multiplier M (n + 1)) * signedCoefficient mask (n + 1) false *
      (↑scale * ↑r ^ (n + 1)) =
    ↑(multiplier M (n + 1)) *
      (signedCoefficient mask (n + 1) true + signedCoefficient mask (n + 1) false) *
      (↑scale * ↑r ^ (n + 1)) by ring, signed_pair]
  push_cast
  ring

/-- Removing the smoothing after taking the height limit yields the signed Poisson
integral and therefore a real marginal correction. -/
theorem landauPolynomial_tendsto {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1)
    (scale : ℝ) (mask : Fin 8) (hm : mask ≠ 0) :
    Tendsto (landauPolynomial scale r mask) atTop
      (𝓝 (↑(scale * signedPoisson r mask) : ℂ)) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto).comp
    ((fejer_cosine_bias r0 r1 mask).const_mul (2 : ℝ) |>.const_mul scale)
  have shifted := (summable_norm_cosineCoefficient r0 r1 mask).of_norm.tsum_eq_zero_add
  simp only [pow_zero, constant_mode mask hm, mul_zero, zero_add] at shifted
  rw [signed_poisson_series r0 r1 mask, constant_mode mask hm, zero_add, ← shifted]
  refine h.congr ?_
  intro M
  exact (landauPolynomial_eq scale r mask hm M).symm

theorem landauPolynomial_odd (scale r : ℝ) (mask : Fin 8) (hm : mask ≠ 0)
    (odd : oddMask mask = true) (M : ℕ) : landauPolynomial scale r mask M = 0 := by
  rw [landauPolynomial_eq scale r mask hm]
  simp [odd_mask_cosine_zero mask odd]

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters
