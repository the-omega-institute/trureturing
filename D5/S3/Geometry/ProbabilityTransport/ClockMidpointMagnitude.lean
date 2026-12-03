/- GID: D5/S3/Geometry/ProbabilityTransport/ClockMidpointMagnitude
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockMidpointMagnitude
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive quotient and cubic-scale bounds for the sharp first-activation tolerance. -/

module

public import D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance
public import Mathlib.Analysis.SpecialFunctions.Arsinh
import D5.S3.Arith.DiophantineApproximation.CountingVolume
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Rationalizing the matching-coordinate difference gives an explicit positive quotient. -/

set_option autoImplicit false

public section

open Real Filter Set
open scoped Topology

open D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
open D5.S3.Geometry.ProbabilityTransport.ClockMidpointTolerance
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability

namespace D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude

noncomputable section

private theorem rationalize_matching_difference (d t : ℝ)
    (hmatch : sinh t + sinh (t + d) = cosh d * (sinh (2*d) + sinh (3*d))) :
    let z := arsinh (cosh d * sinh (5*d/2))
    cosh d * sinh (3*d) - sinh (t+d) =
      sinh (d/2) * sinh d ^ 2 / (cosh d * cosh (5*d/2) + cosh z) := by
  dsimp
  let h := d/2
  let z0 := 5*d/2
  let z := arsinh (cosh d * sinh z0)
  let A := cosh d * cosh z0
  let B := cosh z
  have hsum (a : ℝ) : sinh (a-h) + sinh (a+h) = 2 * sinh a * cosh h := by
    linear_combination (norm := ring) 2 * midpoint_sinh h a
  have hmatch' : sinh (t+h) = cosh d * sinh z0 := by
    have ht := hsum (t+h)
    have hz := hsum z0
    rw [show t+h-h=t by ring, show t+h+h=t+d by dsimp [h]; ring] at ht
    rw [show z0-h=2*d by dsimp [z0,h]; ring,
        show z0+h=3*d by dsimp [z0,h]; ring] at hz
    have he : (sinh (t+h) - cosh d * sinh z0) * cosh h = 0 := by
      linear_combination (norm := ring) (hmatch - ht + cosh d * hz) / 2
    have hc := (mul_eq_zero.mp he).resolve_right (cosh_pos h).ne'
    exact sub_eq_zero.mp hc
  have hzt : t + h = z := by
    rw [← arsinh_sinh (t+h), hmatch']
  have hap : 0 < A + B := add_pos (mul_pos (cosh_pos _) (cosh_pos _)) (cosh_pos _)
  have hprod : (A-B)*(A+B) = sinh d ^ 2 := by
    have hz : sinh z = cosh d * sinh z0 := sinh_arsinh _
    have hs := congrArg (fun x : ℝ => x ^ 2) hz
    have hx := cosh_sq_sub_sinh_sq z0
    have hy := cosh_sq_sub_sinh_sq z
    have hd := cosh_sq_sub_sinh_sq d
    dsimp [A,B]
    linear_combination (norm := ring) cosh d ^ 2 * hx - hy + hd - hs
  change cosh d * sinh (3*d) - sinh (t+d) = sinh h * sinh d ^ 2 / (A+B)
  have hgap : cosh d * sinh (3*d) - sinh (t+d) = sinh h * (A-B) := by
    rw [show 3*d=z0+h by dsimp [z0,h]; ring,
        show t+d=(t+h)+h by dsimp [h]; ring, sinh_add z0 h, sinh_add (t+h) h]
    rw [hmatch', hzt]
    dsimp [A,B]
    ring
  rw [hgap, eq_div_iff hap.ne']
  linear_combination (norm := ring) sinh h * hprod

/-- The least tolerance divided by the common positive response gain. -/
@[expose] def midpointToleranceFactor (d : ℝ) : ℝ :=
  sinh (d/2) * sinh d ^ 2 /
    (cosh d * cosh (5*d/2) + cosh (arsinh (cosh d * sinh (5*d/2))))

/-- As the normalized radius decreases to zero, the cubic coefficient is one quarter. -/
theorem midpoint_tolerance_factor_cubic_limit : Tendsto (fun d => midpointToleranceFactor d / d ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (1/4)) := by
  have hnum1 : Tendsto (fun d : ℝ => sinh (d/2) / d) (𝓝[>] 0) (𝓝 (1/2)) := by
    have hbase : HasDerivAt (fun d : ℝ => d/2) (1/2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    have hder : HasDerivAt (fun d : ℝ => sinh (d/2)) (1/2) 0 := by
      simpa using hbase.sinh
    have h := hder.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    simpa [slope_fun_def_field] using h
  have hnum2 : Tendsto (fun d : ℝ => sinh d / d) (𝓝[>] 0) (𝓝 1) := by
    simpa [slope_fun_def_field] using (hasDerivAt_sinh 0).tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))
  let den := fun d : ℝ =>
    cosh d * cosh (5*d/2) + cosh (arsinh (cosh d * sinh (5*d/2)))
  have hlin : Continuous (fun d : ℝ => 5*d/2) :=
    (continuous_const.mul continuous_id).div_const 2
  have hcont : Continuous den :=
    (continuous_cosh.mul (continuous_cosh.comp hlin)).add
      (continuous_cosh.comp (continuous_arsinh.comp
        (continuous_cosh.mul (continuous_sinh.comp hlin))))
  have hd : Tendsto den (𝓝[>] 0) (𝓝 2) := by
    have hc : Tendsto den (𝓝[>] 0) (𝓝 (den 0)) := hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hzero : den 0 = 2 := by norm_num [den]
    rwa [hzero] at hc
  have heq : (fun d : ℝ => (sinh (d/2) / d) * (sinh d / d) ^ 2 / den d)
      =ᶠ[𝓝[>] (0 : ℝ)] fun d => midpointToleranceFactor d / d ^ 3 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with d hpos
    have hne : d ≠ 0 := ne_of_gt (mem_Ioi.mp hpos)
    dsimp [den, midpointToleranceFactor]
    field_simp
  have hconst : (2 : ℝ) ≠ 0 := by norm_num
  have h := ((hnum1.mul (hnum2.pow 2)).div hd hconst).congr' heq
  have hend : (1 / 2 : ℝ) * 1 ^ 2 / 2 = 1 / 4 := by norm_num
  rw [← hend]
  exact h

private theorem small_exp_upper {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/10000) :
    exp x ≤ 101/100 := by
  have hlt : x < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval hx hlt).trans
  exact (div_le_iff₀ (sub_pos.mpr hlt)).2 (by linarith)

private theorem sinh_upper {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/100) :
    sinh x ≤ 101/100 * x := by
  have hsq : x^2/6 ≤ 1/10000 := by
    nlinarith only [hsmall, mul_nonneg hx (show 0 ≤ 1/100-x by linarith)]
  have hmul := mul_le_mul_of_nonneg_left (small_exp_upper (by positivity) hsq) hx
  exact (Real.sinh_le_mul_exp_sq_div_six hx).trans (by simpa only [mul_comm] using hmul)

private theorem cosh_upper {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/100) :
    cosh x ≤ 101/100 := by
  have hsq : x^2/2 ≤ 1/10000 := by
    nlinarith only [hsmall, mul_nonneg hx (show 0 ≤ 1/100-x by linarith)]
  exact (Real.cosh_le_exp_half_sq x).trans (small_exp_upper (by positivity) hsq)

/-- Explicit bounds for the cubic scale on a small interval of positive radii. -/
theorem midpoint_tolerance_factor_bounds {d : ℝ} (hd : 0 < d) (hsmall : d ≤ 1/1000) :
    (5/21) * d^3 ≤ midpointToleranceFactor d ∧ midpointToleranceFactor d ≤ ((101/100)^3/4) * d^3 := by
  let z := 5*d/2
  let q := cosh d * sinh z
  let den := cosh d * cosh z + cosh (arsinh q)
  change (5/21) * d^3 ≤ sinh (d/2) * sinh d ^ 2 / den ∧
    sinh (d/2) * sinh d ^ 2 / den ≤ ((101/100)^3/4) * d^3
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hcd := cosh_upper hd.le (by linarith [hsmall])
  have hcz := cosh_upper hz (by dsimp [z]; linarith [hsmall])
  have hsz := sinh_upper hz (by dsimp [z]; linarith [hsmall])
  have hq : 0 ≤ q := mul_nonneg (cosh_pos _).le (sinh_nonneg_iff.mpr hz)
  have hqu : q ≤ 1/100 := by
    have h := mul_le_mul hcd hsz (sinh_nonneg_iff.mpr hz) (by norm_num : (0 : ℝ) ≤ 101/100)
    have hbound : (101 / 100 : ℝ) * (101 / 100 * z) ≤ 1 / 100 := by dsimp [z]; linarith [hsmall]
    exact h.trans hbound
  have hb : cosh (arsinh q) ≤ 101/100 := by
    rw [Real.cosh_arsinh]
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith only [mul_nonneg hq (show 0 ≤ 1/100-q by linarith), hqu]
  have hdenlo : 2 ≤ den := by
    have hc := mul_le_mul (one_le_cosh d) (one_le_cosh z) (by norm_num : (0 : ℝ) ≤ 1)
      (cosh_pos d).le
    dsimp only [den]
    linarith only [hc, one_le_cosh (arsinh q)]
  have hdenhi : den ≤ 21/10 := by
    have hc := mul_le_mul hcd hcz (cosh_pos z).le (by norm_num : (0 : ℝ) ≤ 101/100)
    dsimp only [den]
    linarith only [hc,hb]
  have hpden : 0 < den := by linarith only [hdenlo]
  have hdl := self_le_sinh_iff.mpr hd.le
  have hhl := self_le_sinh_iff.mpr (show 0 ≤ d/2 by positivity)
  have hdu := sinh_upper hd.le (by linarith [hsmall])
  have hhu := sinh_upper (show 0 ≤ d/2 by positivity) (by linarith [hsmall])
  have hl2 := pow_le_pow_left₀ hd.le hdl 2
  have hu2 := pow_le_pow_left₀ (sinh_pos_iff.mpr hd).le hdu 2
  have hlo := mul_le_mul hhl hl2 (sq_nonneg d) (sinh_nonneg_iff.mpr (by positivity : 0 ≤ d/2))
  have hhi := mul_le_mul hhu hu2 (sq_nonneg (sinh d)) (by positivity : 0 ≤ 101/100*(d/2))
  rw [le_div_iff₀ hpden, div_le_iff₀ hpden]
  constructor
  · have hD := mul_le_mul_of_nonneg_left hdenhi (by positivity : 0 ≤ (5/21) * d^3)
    linarith only [hlo,hD]
  · have hD := mul_le_mul_of_nonneg_left hdenlo (by positivity : 0 ≤ ((101/100)^3/4) * d^3)
    linarith only [hhi,hD]

/-- The positive quotient is the exact fitting threshold and admits explicit cubic bounds. -/
theorem midpoint_fits_iff_rationalized_tolerance {n : ℕ} (rate : Fin (n + 1) → ℝ) (b : ℝ)
    (hb : 0 < b) (hs : 0 < rate 0)
    (hgap : ∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) :
    let J := log 2 / sqrt 2
    let d := rate 0 * b
    let ε := J * midpointToleranceFactor d
    (∀ τ : ℝ,
      (∃ u, |u| ≤ b ∧ Fits (firstColumns rate b u) (endpointMidpoint rate b) τ) ↔ ε ≤ τ) ∧
    (d ≤ 1 / 1000 →
      J * ((5 / 21) * d ^ 3) ≤ ε ∧ ε ≤ J * (((101 / 100) ^ 3 / 4) * d ^ 3)) := by
  dsimp only
  let J := log 2 / sqrt 2
  let d := rate 0 * b
  let a := firstColumns rate b
  let r := endpointMidpoint rate b
  obtain ⟨u, hu, hsplit, _, _, hfit, _⟩ := endpoint_midpoint_sharp_tolerance rate b hb hs hgap
  have hwin : |u| ≤ b := abs_le.mpr ⟨by linarith [hu.1], hu.2.le⟩
  have hsum := (hsplit u hwin).2 rfl
  let t := rate 0 * (2*b + u)
  have hx : a u 0 0 = J * sinh t := by
    simpa [a,J,t] using first_column rate b u hb hwin hs 0
  have hy : a u 0 1 = J * sinh (t+d) := by
    simpa [a,J,t,d] using first_column rate b u hb hwin hs 1
  have hrk (k : Fin 2) : r k = J * (cosh d * sinh ((2 + (k.val : ℝ)) * d)) := by
    change (firstColumns rate b (-b) 0 k + firstColumns rate b b 0 k) / 2 = _
    rw [first_column rate b (-b) hb (by simp [abs_of_pos hb]) hs,
        first_column rate b b hb (by simp [abs_of_pos hb]) hs]
    have h := midpoint_sinh d ((2 + (k.val : ℝ)) * d)
    have hminus : rate 0 * (2*b + -b) + (k.val : ℝ)*(rate 0*b) =
        (2 + (k.val : ℝ))*d - d := by dsimp [d]; ring
    have hplus : rate 0 * (2*b + b) + (k.val : ℝ)*(rate 0*b) =
        (2 + (k.val : ℝ))*d + d := by dsimp [d]; ring
    rw [hminus,hplus]
    change (J * _ + J * _) / 2 = _
    linear_combination (norm := ring) J * h
  have hrx : r 0 = J * (cosh d * sinh (2*d)) := by simpa using hrk 0
  have hry : r 1 = J * (cosh d * sinh (3*d)) := by
    have h := hrk 1
    simpa only [Fin.val_one, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num] using h
  change a u 0 0 + a u 0 1 = r 0 + r 1 at hsum
  rw [hx,hy,hrx,hry] at hsum
  have hp : 0 < J := gain_positive
  have hmatch : sinh t + sinh (t+d) = cosh d * (sinh (2*d) + sinh (3*d)) := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination (norm := ring) hsum
  have hgapform : r 1 - a u 0 1 = J * midpointToleranceFactor d := by
    rw [hry,hy, ← mul_sub]
    exact congrArg (J * ·) (rationalize_matching_difference d t hmatch)
  constructor
  · intro τ
    have h := hfit τ
    change (∃ v, |v| ≤ b ∧ Fits (a v) r τ) ↔ r 1 - a u 0 1 ≤ τ at h
    rw [hgapform] at h
    exact h
  · intro hsmall
    obtain ⟨lower, upper⟩ := midpoint_tolerance_factor_bounds (mul_pos hs hb) hsmall
    exact ⟨mul_le_mul_of_nonneg_left lower hp.le, mul_le_mul_of_nonneg_left upper hp.le⟩

end

end D5.S3.Geometry.ProbabilityTransport.ClockMidpointMagnitude
