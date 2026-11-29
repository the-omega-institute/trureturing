/- GID: D5/S3/Weil/ZetaExplicit/RealTwistMasking
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaExplicit/RealTwistMasking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A centered real twist masks an unbounded scalar mode in every numerical upper inequality. -/

module

public import OmegaBuild.Commands
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A finite reflection-symmetric spectral family with exact centering and negative twisted errors.
The construction concerns numerical inequalities and finite spectral data, without asserting a
Dirichlet Euler product or a realization by von Mangoldt coefficients. -/

compile_only_with_mathlib

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Filter MeasureTheory Set
namespace D5.S3.Weil.ZetaExplicit.RealTwistMasking

private def c (τ : ℝ) : ℝ := τ^2 + 3/16
private def q (τ : ℝ) : ℝ := (c τ)^2 + τ^2/4
private def a (τ : ℝ) : ℝ := c τ / q τ
private def b (τ : ℝ) : ℝ := τ / (2*q τ)

/-- The untwisted four-zero error in logarithmic coordinates. -/
def scalarError (τ t : ℝ) : ℝ :=
  2 * (Real.exp (-t/4) * (a τ * Real.cos (τ*t) - b τ * Real.sin (τ*t)) +
    Real.exp (-3*t/4) * (a τ * Real.cos (τ*t) + b τ * Real.sin (τ*t)) -
    a τ * Real.exp (-t))

/-- The exactly centered error after adding the reflected real twisted zeros. -/
def twistedError (τ t : ℝ) : ℝ := scalarError τ t -
  (64/7) * (Real.exp (-t/8) + Real.exp (-7*t/8) - Real.exp (-t)) + Real.exp (-t)

private def rho (τ : ℝ) : ℂ := 3/4 + τ*Complex.I
private def sigma (τ : ℝ) : ℂ := 1/4 + τ*Complex.I

/-- The signed simple-pole expansion, including the literal minus one. -/
def signedLogDerivative (τ : ℝ) (s : ℂ) : ℂ :=
  1/(s-7/8) + 1/(s-1/8) -
    (1/(s-rho τ) + 1/(s-star (rho τ)) +
      1/(s-sigma τ) + 1/(s-star (sigma τ))) - 1

private lemma coeff_bounds {τ : ℝ} (hτ : 2 ≤ τ) :
    0 < a τ ∧ a τ ≤ 1/4 ∧ 0 ≤ b τ ∧ b τ ≤ 1/4 := by
  have ht : 0 ≤ τ := by linarith
  have ht2 : 4 ≤ τ^2 := by nlinarith [sq_nonneg (τ-2)]
  have htwo : 2*τ ≤ τ^2 := by
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hτ)]
  have hc : 4 ≤ c τ := by dsimp [c]; linarith
  have hct : τ ≤ c τ := by dsimp [c]; nlinarith
  have hcc : 4*c τ ≤ (c τ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ c τ by linarith) (sub_nonneg.mpr hc)]
  have hq : 0 < q τ := by dsimp [q]; nlinarith [sq_nonneg τ]
  have hqq : τ^2 ≤ q τ := by
    dsimp [q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hct) (show 0 ≤ c τ+τ by linarith)]
  dsimp [a, b]
  refine ⟨div_pos (by linarith) hq, ?_, div_nonneg ht (by positivity), ?_⟩
  · apply (div_le_iff₀ hq).2
    dsimp [q]
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 2*q τ)).2
    nlinarith

private lemma scalar_bound {τ t : ℝ} (hτ : 2 ≤ τ) (ht : 0 ≤ t) :
    |scalarError τ t| ≤ 3 * Real.exp (-t/8) := by
  obtain ⟨ha, ha', hb, hb'⟩ := coeff_bounds hτ
  have hcos : |a τ * Real.cos (τ*t)| ≤ a τ := by
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (Real.abs_cos_le_one _)
  have hsin : |b τ * Real.sin (τ*t)| ≤ b τ := by
    rw [abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_right hb (Real.abs_sin_le_one _)
  have hp : |a τ * Real.cos (τ*t) + b τ * Real.sin (τ*t)| ≤ 1/2 :=
    (abs_add _ _).trans (by linarith)
  have hm : |a τ * Real.cos (τ*t) - b τ * Real.sin (τ*t)| ≤ 1/2 :=
    (abs_sub _ _).trans (by linarith)
  have e1 : Real.exp (-t/4) ≤ Real.exp (-t/8) := Real.exp_le_exp.mpr (by linarith)
  have e3 : Real.exp (-3*t/4) ≤ Real.exp (-t/8) := Real.exp_le_exp.mpr (by linarith)
  have e4 : Real.exp (-t) ≤ Real.exp (-t/8) := Real.exp_le_exp.mpr (by linarith)
  unfold scalarError
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2 * (Real.exp (-t/4) * (1/2) + Real.exp (-3*t/4) * (1/2) +
        a τ * Real.exp (-t)) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add
        ((abs_add _ _).trans (by simpa [abs_mul, Real.exp_nonneg] using
          add_le_add (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_left hp (Real.exp_nonneg _))))
        (by rw [abs_mul, abs_of_pos ha, abs_of_pos (Real.exp_pos _)]))
    _ ≤ 2 * (Real.exp (-t/8) * (1/2) + Real.exp (-t/8) * (1/2) +
        (1/4) * Real.exp (-t/8)) := by gcongr
    _ ≤ _ := by nlinarith [Real.exp_pos (-t/8)]

private lemma twisted_bounds {τ t : ℝ} (hτ : 2 ≤ τ) (ht : 0 ≤ t) :
    twistedError τ t ≤ -4 * Real.exp (-t/8) ∧
      |twistedError τ t| ≤ 23 * Real.exp (-t/8) := by
  have hs := scalar_bound hτ ht
  have h0 := Real.exp_pos (-t/8)
  have h1 : Real.exp (-t) ≤ Real.exp (-t/8) := Real.exp_le_exp.mpr (by linarith)
  have h7 : Real.exp (-7*t/8) ≤ Real.exp (-t/8) := Real.exp_le_exp.mpr (by linarith)
  have h17 : Real.exp (-t) ≤ Real.exp (-7*t/8) := Real.exp_le_exp.mpr (by linarith)
  have e1 := Real.exp_pos (-t)
  have e7 := Real.exp_pos (-7*t/8)
  rw [abs_le] at hs
  unfold twistedError
  constructor
  · linarith
  · rw [abs_le]
    constructor <;> linarith

private lemma raw_upper {τ : ℝ} (hτ : 2 ≤ τ) {φ B T x y : ℝ}
    (hφ : 1 ≤ φ) (hB : 0 ≤ B) (hT : B ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    B * (twistedError τ x / φ - twistedError τ y / φ) + T * twistedError τ y ≤ 0 := by
  have hp : 0 < φ := by linarith
  have hbf : B/φ ≤ B := (div_le_self hB hφ)
  have rx : twistedError τ x ≤ 0 := (twisted_bounds hτ hx).1.trans
    (by linarith [Real.exp_pos (-x/8)])
  have ry : twistedError τ y ≤ 0 := (twisted_bounds hτ hy).1.trans
    (by linarith [Real.exp_pos (-y/8)])
  calc
    _ = (B/φ)*twistedError τ x + (T-B/φ)*twistedError τ y := by ring
    _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) rx)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) ry)

private lemma resonant_phase (k j : ℕ) :
    (k : ℝ)*Real.pi/Real.log 2 * (6*j*Real.log 2) =
      ((3*k*j : ℕ) : ℝ) * (2*Real.pi) := by
  have hl : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  field_simp [hl]
  <;> ring

private lemma sample_scalar (k j : ℕ) :
    scalarError ((k:ℝ)*Real.pi/Real.log 2) (6*j*Real.log 2) =
      2*a ((k:ℝ)*Real.pi/Real.log 2) *
        (Real.exp (-(6*j*Real.log 2)/4) + Real.exp (-3*(6*j*Real.log 2)/4) -
          Real.exp (-(6*j*Real.log 2))) := by
  simp only [scalarError, resonant_phase, Real.cos_nat_mul_two_pi, Real.sin_nat_mul_two_pi]
  ring

private lemma resonant_large {k : ℕ} (hk : 1 ≤ k) :
    2 ≤ (k:ℝ)*Real.pi/Real.log 2 := by
  have hl := Real.log_pos (x:=2) (by norm_num)
  have hlu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpi := mul_le_mul_of_nonneg_right hk' Real.pi_pos.le
  apply (le_div_iff₀ hl).2
  nlinarith [Real.pi_gt_three]

private lemma sample_denominator (j : ℕ) :
    (((2:ℝ)^j)^3) = Real.exp ((6*j*Real.log 2)/2) := by
  calc
    _ = (Real.exp (Real.log 2)^j)^3 := by rw [Real.exp_log (by norm_num : (0:ℝ)<2)]
    _ = (Real.exp ((j:ℝ)*Real.log 2))^3 := by rw [Real.exp_nat_mul]
    _ = Real.exp (3*((j:ℝ)*Real.log 2)) := by rw [Real.exp_nat_mul]
    _ = _ := by congr 1; ring

private lemma sample_diverges {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun j : ℕ =>
      (Real.exp (6*j*Real.log 2) * scalarError ((k:ℝ)*Real.pi/Real.log 2)
        (6*j*Real.log 2) + 1) / (((2:ℝ)^j)^3)) atTop atTop := by
  let τ := (k:ℝ)*Real.pi/Real.log 2
  obtain ⟨ha, ha', _, _⟩ := coeff_bounds (resonant_large hk)
  have hg : Tendsto (fun j : ℕ => 2*a τ*Real.exp ((6*j*Real.log 2)/4)) atTop atTop := by
    have hn : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hj : Tendsto (fun j : ℕ => (6*j*Real.log 2)/4) atTop atTop := by
      convert hn.const_mul_atTop (r := (3/2:ℝ)*Real.log 2) (by positivity) using 1 <;>
        funext j <;> ring
    exact (Real.tendsto_exp_atTop.comp hj).const_mul_atTop (r := 2*a τ) (by positivity)
  apply tendsto_atTop_mono (fun j => ?_) hg
  rw [sample_scalar, sample_denominator]
  have he := Real.exp_pos ((6*(j:ℝ)*Real.log 2)/2)
  apply (le_div_iff₀ he).2
  have ht : 0 ≤ (6*(j:ℝ)*Real.log 2) := by positivity
  have h14 := Real.exp_pos (-(6*(j:ℝ)*Real.log 2)/4)
  have h12 := Real.exp_pos (-(6*(j:ℝ)*Real.log 2)/2)
  have hmul1 : Real.exp (6*j*Real.log 2) * Real.exp (-(6*j*Real.log 2)/4) =
      Real.exp ((6*j*Real.log 2)/4) * Real.exp ((6*j*Real.log 2)/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1 <;> ring
  have hmul2 : Real.exp (6*j*Real.log 2) * Real.exp (-3*(6*j*Real.log 2)/4) =
      Real.exp ((6*j*Real.log 2)/4) := by rw [← Real.exp_add]; congr 1 <;> ring
  have hmul3 : Real.exp (6*j*Real.log 2) * Real.exp (-(6*j*Real.log 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hg1 : 1 ≤ Real.exp ((6*(j:ℝ)*Real.log 2)/4) := Real.one_le_exp (by positivity)
  rw [show Real.exp (6*j*Real.log 2) *
      (2*a ((k:ℝ)*Real.pi/Real.log 2) *
        (Real.exp (-(6*j*Real.log 2)/4) + Real.exp (-3*(6*j*Real.log 2)/4) -
          Real.exp (-(6*j*Real.log 2)))) + 1 =
      2*a ((k:ℝ)*Real.pi/Real.log 2) *
        (Real.exp (6*j*Real.log 2)*Real.exp (-(6*j*Real.log 2)/4)) +
      2*a ((k:ℝ)*Real.pi/Real.log 2) *
        (Real.exp (6*j*Real.log 2)*Real.exp (-3*(6*j*Real.log 2)/4)) -
      2*a ((k:ℝ)*Real.pi/Real.log 2) *
        (Real.exp (6*j*Real.log 2)*Real.exp (-(6*j*Real.log 2))) + 1 by ring,
    hmul1, hmul2, hmul3]
  dsimp [τ] at *
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hg1)]

private def mode (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((z-1)*t)/(z*(1-z)) - Complex.exp (-t)/z

private lemma coefficient (τ : ℝ) :
    (1/(rho τ*(1-rho τ))).re = a τ ∧
      (1/(rho τ*(1-rho τ))).im = b τ := by
  have hc : 0 < c τ := by dsimp [c]; positivity
  have hq : q τ ≠ 0 := ne_of_gt (by dsimp [q]; positivity)
  have he : rho τ*(1-rho τ) = (c τ:ℂ) - (τ/2)*Complex.I := by
    apply Complex.ext <;> simp [rho, c, Complex.mul_re, Complex.mul_im] <;> ring
  have hn : (c τ:ℂ) - (τ/2)*Complex.I ≠ 0 := by
    intro hh
    have hh' := congrArg Complex.re hh
    simp at hh'
    exact hc.ne' hh'
  have hm : ((a τ:ℂ)+(b τ:ℂ)*Complex.I) *
      ((c τ:ℂ)-(τ/2)*Complex.I) = 1 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, a, b]
    all_goals field_simp [hq] <;> dsimp [q] <;> ring
  have hA : 1/(rho τ*(1-rho τ)) = (a τ:ℂ)+(b τ:ℂ)*Complex.I := by
    rw [he]
    exact (div_eq_iff hn).2 hm.symm
  simp [hA]

private lemma mode_conj (z : ℂ) (t : ℝ) :
    mode (star z) t = star (mode z t) := by
  simp [mode, ← Complex.exp_conj]

private lemma mode_reflection {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1) (t : ℝ) :
    mode z t + mode (1-z) t = (1/(z*(1-z))) *
      (Complex.exp ((z-1)*t) + Complex.exp (-z*t) - Complex.exp (-t)) := by
  have h1z : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have e1 : (1-z-1)*(t:ℂ) = -z*t := by ring
  have e2 : 1-(1-z) = z := by ring
  unfold mode
  rw [e1,e2]
  field_simp [hz,h1z]
  <;> ring

private lemma modes_scalar (τ t : ℝ) :
    (scalarError τ t : ℂ) = mode (rho τ) t + mode (star (rho τ)) t +
      mode (sigma τ) t + mode (star (sigma τ)) t := by
  have hreflect : sigma τ = 1-star (rho τ) := by
    apply Complex.ext <;> simp [rho, sigma] <;> ring
  have hreflect' : star (sigma τ) = 1-rho τ := by rw [hreflect]; simp
  have hz : rho τ ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num [rho] at this
  have hz1 : rho τ ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [rho] at this
  have eR : (rho τ-1)*(t:ℂ) = (-t/4:ℝ) + (τ*t)*Complex.I := by
    apply Complex.ext <;> simp [rho,Complex.mul_re,Complex.mul_im] <;> ring
  have eS : -rho τ*(t:ℂ) = (-3*t/4:ℝ) - (τ*t)*Complex.I := by
    apply Complex.ext <;> simp [rho,Complex.mul_re,Complex.mul_im] <;> ring
  have hc := coefficient τ
  have hpair : (mode (rho τ) t + mode (1-rho τ) t).re = scalarError τ t/2 := by
    rw [mode_reflection hz hz1]
    simp only [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im]
    simp only [hc.1,hc.2]
    rw [eR,eS]
    simp [Complex.exp_re,Complex.exp_im,scalarError,Real.cos_neg,Real.sin_neg]
    <;> ring
  have hconj : mode (1-star (rho τ)) t = star (mode (1-rho τ) t) := by
    simpa using mode_conj (1-rho τ) t
  have hsplit : mode (rho τ) t + mode (star (rho τ)) t +
      mode (sigma τ) t + mode (star (sigma τ)) t =
      (mode (rho τ) t + mode (1-rho τ) t) + star (mode (rho τ) t + mode (1-rho τ) t) := by
    rw [hreflect,hreflect',mode_conj,hconj]
    simp only [star_add]
    ring
  rw [hsplit]
  apply Complex.ext <;> simp [hpair] <;> ring

private lemma mode_laplace {z s : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (h : z.re < s.re) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => mode z t * Complex.exp ((1-s)*t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, mode z t * Complex.exp ((1-s)*t)) =
      (-1/(s-z)/s + 1/(1-z))/(s-1) := by
  have hi := integrableOn_exp_mul_complex_Ioi (a:=z-s) (by simp; linarith) 0
  have hj := integrableOn_exp_mul_complex_Ioi (a:= -s) (by simp; linarith) 0
  have heq (t : ℝ) : mode z t * Complex.exp ((1-s)*t) =
      Complex.exp ((z-s)*t)/(z*(1-z)) - Complex.exp (-s*t)/z := by
    unfold mode
    simp only [sub_mul, div_mul_eq_mul_div, ← Complex.exp_add]
    push_cast
    congr 2 <;> ring
  simp_rw [heq]
  refine ⟨(hi.div_const _).sub (hj.div_const _), ?_⟩
  rw [integral_sub (hi.div_const _) (hj.div_const _), integral_div_const,
    integral_div_const, integral_exp_mul_complex_Ioi (by simp; linarith),
    integral_exp_mul_complex_Ioi (by simp; linarith)]
  simp only [mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have hsz : s-z ≠ 0 := by intro hh; have := congrArg Complex.re hh; simp at this; linarith
  have hzs : z-s ≠ 0 := by intro hh; have := congrArg Complex.re hh; simp at this; linarith
  field_simp [hz, sub_ne_zero.mpr hz1.symm, hs0, sub_ne_zero.mpr hs1, hsz, hzs]
  <;> ring

private lemma real_modes (t : ℝ) :
    mode (7/8) t + mode (1/8) t =
      ((64/7 : ℝ)*(Real.exp (-t/8)+Real.exp (-7*t/8)-Real.exp (-t)) : ℝ) := by
  unfold mode
  have e1 : (((7/8:ℂ)-1)*t) = ((-t/8:ℝ):ℂ) := by push_cast; ring
  have e2 : (((1/8:ℂ)-1)*t) = ((-7*t/8:ℝ):ℂ) := by push_cast; ring
  rw [e1, e2]
  push_cast
  norm_num
  ring

private lemma centered_laplace {τ : ℝ} {s : ℂ} (hs : 7/8 < s.re) (hs1 : s ≠ 1) :
    (∫ t : ℝ in Ioi 0, (twistedError τ t : ℂ)*Complex.exp ((1-s)*t)) =
      (signedLogDerivative τ s/s - signedLogDerivative τ 1)/(s-1) := by
  have hs0 : s ≠ 0 := by intro h; subst s; norm_num at hs
  have hre : (rho τ).re = 3/4 := by simp [rho]
  have hse : (sigma τ).re = 1/4 := by simp [sigma]
  have nz {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) : z ≠ 0 ∧ z ≠ 1 := by
    constructor <;> intro hh <;> subst z <;> norm_num at *
  have hr0 := nz (z:=rho τ) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hc0 := nz (z:=star (rho τ)) (by simpa using (show 0 < (rho τ).re by rw [hre]; norm_num))
    (by simpa using (show (rho τ).re < 1 by rw [hre]; norm_num))
  have hl0 := nz (z:=sigma τ) (by rw [hse]; norm_num) (by rw [hse]; norm_num)
  have hd0 := nz (z:=star (sigma τ)) (by simpa using (show 0 < (sigma τ).re by rw [hse]; norm_num))
    (by simpa using (show (sigma τ).re < 1 by rw [hse]; norm_num))
  obtain ⟨hrI, hr⟩ := mode_laplace hr0.1 hr0.2 hs0 hs1 (by rw [hre]; linarith) (by linarith)
  obtain ⟨hcI, hc⟩ := mode_laplace hc0.1 hc0.2 hs0 hs1 (by simpa using (show (rho τ).re < s.re by rw [hre]; linarith)) (by linarith)
  obtain ⟨hlI, hl⟩ := mode_laplace hl0.1 hl0.2 hs0 hs1 (by rw [hse]; linarith) (by linarith)
  obtain ⟨hdI, hd⟩ := mode_laplace hd0.1 hd0.2 hs0 hs1 (by simpa using (show (sigma τ).re < s.re by rw [hse]; linarith)) (by linarith)
  obtain ⟨h7I, h7⟩ := mode_laplace (z:=7/8) (by norm_num) (by norm_num) hs0 hs1 (by simpa) (by linarith)
  obtain ⟨h1I, h1⟩ := mode_laplace (z:=1/8) (by norm_num) (by norm_num) hs0 hs1 (by norm_num; linarith) (by linarith)
  have hi := integrableOn_exp_mul_complex_Ioi (a:= -s) (by simp; linarith) 0
  have heq (t : ℝ) : (twistedError τ t : ℂ)*Complex.exp ((1-s)*t) =
      mode (rho τ) t * Complex.exp ((1-s)*t) +
      mode (star (rho τ)) t * Complex.exp ((1-s)*t) +
      mode (sigma τ) t * Complex.exp ((1-s)*t) +
      mode (star (sigma τ)) t * Complex.exp ((1-s)*t) -
      (mode (7/8) t * Complex.exp ((1-s)*t) + mode (1/8) t * Complex.exp ((1-s)*t)) +
      Complex.exp (-s*t) := by
    have he : Complex.exp (-s*t) = (Real.exp (-t):ℂ)*Complex.exp ((1-s)*t) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have htop : (twistedError τ t:ℂ) = (scalarError τ t:ℂ) -
        (((64/7:ℝ)*(Real.exp (-t/8)+Real.exp (-7*t/8)-Real.exp (-t))):ℝ) +
        (Real.exp (-t):ℂ) := by
      unfold twistedError
      push_cast <;> rfl
    rw [htop, modes_scalar, ← real_modes, he]
    ring
  simp_rw [heq]
  rw [integral_add ((hrI.add hcI |>.add hlI |>.add hdI).sub (h7I.add h1I)) hi,
    integral_sub (hrI.add hcI |>.add hlI |>.add hdI) (h7I.add h1I),
    integral_add (hrI.add hcI |>.add hlI) hdI,
    integral_add (hrI.add hcI) hlI, integral_add hrI hcI, integral_add h7I h1I,
    hr, hc, hl, hd, h7, h1, integral_exp_mul_complex_Ioi (by simp; linarith)]
  simp only [mul_zero, Complex.exp_zero, neg_div_neg_eq]
  unfold signedLogDerivative
  have he : (1:ℂ)/s = (-1/s+1)/(s-1) := by
    field_simp [hs0, sub_ne_zero.mpr hs1]
    <;> ring
  rw [he]
  simp only [div_eq_mul_inv]
  ring

/-- A single centered spectral family satisfies all raw two-scale upper bounds, but its
scalar error divided by the square root diverges along integer sixth-power samples. -/
theorem real_twist_masking_countermodel (k : ℕ) (hk : 1 ≤ k) :
    let τ := (k:ℝ)*Real.pi/Real.log 2
    (∀ t : ℝ, 0 ≤ t → twistedError τ t ≤ -4*Real.exp (-t/8) ∧
      |twistedError τ t| ≤ 23*Real.exp (-t/8)) ∧
    (∀ φ B T x y : ℝ, 1 ≤ φ → 0 ≤ B → B ≤ T → 0 ≤ x → 0 ≤ y →
      B*(twistedError τ x/φ-twistedError τ y/φ)+T*twistedError τ y ≤ 0) ∧
    (∀ s : ℂ, 7/8 < s.re → s ≠ 1 →
      (∫ t : ℝ in Ioi 0, (twistedError τ t:ℂ)*Complex.exp ((1-s)*t)) =
        (signedLogDerivative τ s/s-signedLogDerivative τ 1)/(s-1)) ∧
    Tendsto (fun j : ℕ =>
      (Real.exp (6*j*Real.log 2)*scalarError τ (6*j*Real.log 2)+1)/(((2:ℝ)^j)^3))
      atTop atTop := by
  dsimp only
  exact ⟨fun _ ht => twisted_bounds (resonant_large hk) ht,
    fun _ _ _ _ _ hp hb hT hx hy => raw_upper (resonant_large hk) hp hb hT hx hy,
    fun _ hs hs1 => centered_laplace hs hs1, sample_diverges hk⟩

#print axioms real_twist_masking_countermodel

end D5.S3.Weil.ZetaExplicit.RealTwistMasking
