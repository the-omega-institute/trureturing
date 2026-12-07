/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.ImproperIntegrals]
   utility: none
   digest: Determine the three-node derivative threshold scale for varying endpoint gaps. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The normalized two-gap kernel has constant mass for every gap ratio. A linear error
bound uniform in that ratio gives the threshold scale for two independent rates of
approach to depth one. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale

open NymanPrescribedUpperBlock (residual)

private def shape (r v : ℝ) : ℝ :=
  (1+r) * (1+v^2)⁻¹ * (1+(r*v)^2)⁻¹

private theorem shape_integrable {r : ℝ} (hr : 0 ≤ r) :
    Integrable (shape r) := by
  refine (integrable_inv_one_add_sq.const_mul (1+r)).mono'
    (show Measurable (shape r) by unfold shape; fun_prop).aestronglyMeasurable ?_
  exact ae_of_all _ (fun v => by
    have h1 : (1+(r*v)^2)⁻¹ ≤ 1 := by
      simpa only [inv_one] using inv_anti₀ (show (0 : ℝ) < 1 by norm_num)
        (show (1 : ℝ) ≤ 1+(r*v)^2 by nlinarith [sq_nonneg (r*v)])
    unfold shape
    rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (1+r) * (1+v^2)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by simp [mul_comm])

private theorem shape_mass {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (∫ v in Ioi (0 : ℝ), shape r v) = Real.pi/2 := by
  have h := NymanThreeEndpointThresholdScale.shape_integral 1 r⁻¹ (by norm_num)
    (by simpa only [inv_one] using inv_strictAnti₀ hr hr1)
  have heq (v : ℝ) : shape r v = ((1+r) * (r⁻¹)^2) *
      (((v^2+1^2)*(v^2+(r⁻¹)^2))⁻¹) := by
    have h₁ : (0 : ℝ) < 1+v^2 := by positivity
    have h₂ : (0 : ℝ) < 1+(r*v)^2 := by positivity
    have h₃ : (0 : ℝ) < v^2+1^2 := by positivity
    have h₄ : (0 : ℝ) < v^2+(r⁻¹)^2 := by positivity
    unfold shape
    field_simp [hr.ne', h₁.ne', h₂.ne', h₃.ne', h₄.ne']
    ring
  simp_rw [heq]
  rw [integral_const_mul, h]
  have h₅ : (0 : ℝ) < 1+r⁻¹ := by positivity
  have h₆ : (0 : ℝ) < 1+r := by positivity
  field_simp [hr.ne',h₅.ne',h₆.ne']
  ring

private def smoothFactor (k : ℕ) (p x v : ℝ) : ℝ :=
  ((1+(p*v)^2)⁻¹)^2 * ((1+(p*v)^2-x)⁻¹)^(k+1)

private def errorFactor (k : ℕ) : ℝ := (2 : ℝ)^(k+2) * ((k : ℝ)+2)

private theorem smoothFactor_error (k : ℕ) {p x v : ℝ} (hx : x ≤ 1 / 2) :
    0 ≤ ((1-x)⁻¹)^(k+1) - smoothFactor k p x v ∧
      ((1-x)⁻¹)^(k+1) - smoothFactor k p x v ≤
        errorFactor k * ((p*v)^2 / (1+(p*v)^2)) := by
  let a : ℝ := 1-x
  let s : ℝ := (p*v)^2
  let u : ℝ := a⁻¹
  let w : ℝ := (a+s)⁻¹
  let A : ℝ := (1+s)⁻¹
  have ha : 1 / 2 ≤ a := by dsimp [a]; linarith
  have ha₀ : 0 < a := by linarith
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hw₀ : 0 ≤ w := inv_nonneg.mpr (by linarith)
  have hwu : w ≤ u := inv_anti₀ ha₀ (by linarith)
  have hu₂ : u ≤ 2 := by simpa [u] using inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) ha
  have hA₀ : 0 ≤ A := inv_nonneg.mpr (by linarith)
  have hA₁ : A ≤ 1 := by
    simpa [A] using inv_anti₀ (zero_lt_one : (0 : ℝ) < 1) (show 1 ≤ 1+s by linarith)
  have hsub : u-w ≤ 4*(s/(1+s)) := by
    have heq : u-w = s/(a*(a+s)) := by
      dsimp [u,w]
      field_simp [ha₀.ne', (show 0 < a+s by linarith).ne']
      <;> ring
    rw [heq]
    calc
      _ ≤ s / ((1+s)/4) := by
        apply div_le_div_of_nonneg_left hs (by positivity)
        have hprod := mul_le_mul ha (show (1+s)/2 ≤ a+s by linarith)
          (by positivity : 0 ≤ (1+s)/2) ha₀.le
        linarith only [hprod]
      _ = 4*(s/(1+s)) := by
        field_simp [show 1+s ≠ 0 by positivity]
        <;> ring
  have hpw : w^(k+1) ≤ u^(k+1) := pow_le_pow_left₀ hw₀ hwu _
  have hpow : u^(k+1) - w^(k+1) ≤ 4*(s/(1+s))*((k : ℝ)+1)*2^k := by
    have h := abs_pow_sub_pow_le u w (k+1)
    rw [abs_of_nonneg (sub_nonneg.mpr hpw), abs_of_nonneg (sub_nonneg.mpr hwu),
      abs_of_nonneg (hw₀.trans hwu), abs_of_nonneg hw₀, max_eq_left hwu,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    refine h.trans ?_
    gcongr
  have hA : 1-A^2 ≤ 2*(s/(1+s)) := by
    have hid : 1-A = s/(1+s) := by
      dsimp [A]
      field_simp [show (1+s) ≠ 0 by positivity]
      ring
    rw [show 1-A^2 = (1-A)*(1+A) by ring, hid]
    calc
      _ ≤ s/(1+s)*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hA₂ : A^2 ≤ 1 := by simpa using pow_le_pow_left₀ hA₀ hA₁ 2
  have hw₂ : w^(k+1) ≤ (2 : ℝ)^(k+1) := pow_le_pow_left₀ hw₀ (hwu.trans hu₂) _
  have hprod : w^(k+1)*(1-A^2) ≤ (2 : ℝ)^(k+1)*(2*(s/(1+s))) :=
    mul_le_mul hw₂ hA (sub_nonneg.mpr hA₂) (by positivity)
  have hsmooth : smoothFactor k p x v = A^2*w^(k+1) := by
    unfold smoothFactor
    dsimp [A,w,a,s]
    rw [show 1-x+(p*v)^2 = 1+(p*v)^2-x by ring]
  rw [hsmooth]
  change 0 ≤ u^(k+1) - A^2*w^(k+1) ∧
    u^(k+1) - A^2*w^(k+1) ≤ errorFactor k * (s/(1+s))
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hA₂ (pow_nonneg hw₀ (k+1))
    linarith only [hmul,hpw]
  · calc
      _ = (u^(k+1)-w^(k+1)) + w^(k+1)*(1-A^2) := by ring
      _ ≤ 4*(s/(1+s))*((k : ℝ)+1)*2^k + 2^(k+1)*(2*(s/(1+s))) := add_le_add hpow hprod
      _ = _ := by
        unfold errorFactor
        rw [show k+2 = (k+1)+1 by omega, pow_succ (2 : ℝ) (k+1), pow_succ (2 : ℝ) k]
        ring

private theorem shape_bound {r : ℝ} (hr : r ∈ Ioo 0 1) (v : ℝ) :
    0 ≤ shape r v ∧ shape r v ≤ 2*(1+v^2)⁻¹ := by
  have hr₀ := hr.1
  have hr₁ := hr.2
  have hInv : (1+(r*v)^2)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ (zero_lt_one : (0 : ℝ) < 1)
      (le_add_of_nonneg_right (sq_nonneg (r*v)))
  unfold shape
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (1+r)*(1+v^2)⁻¹*1 := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ ≤ _ := by rw [mul_one]; gcongr; linarith

private theorem varying_shape_integral_error (k : ℕ) {p r x : ℝ}
    (hp : 0 < p) (hr : r ∈ Ioo 0 1) (hx : x ≤ 1 / 2) :
    |(∫ v in Ioi 0, shape r v * smoothFactor k p x v) -
      ((1-x)⁻¹)^(k+1) * (Real.pi/2)| ≤ Real.pi * errorFactor k * p := by
  let L := ((1-x)⁻¹)^(k+1)
  let f := fun v : ℝ => shape r v * (smoothFactor k p x v - L)
  let g := fun v : ℝ => (2*errorFactor k*p^2)*(1+(p*v)^2)⁻¹
  have hg : Integrable g := (integrable_inv_one_add_mul_sq hp.ne').const_mul _
  have hpoint (v : ℝ) : ‖f v‖ ≤ g v := by
    have hs := shape_bound hr v
    have hf := smoothFactor_error k (p := p) (v := v) hx
    have hC : 0 ≤ errorFactor k := by unfold errorFactor; positivity
    dsimp only [f,g,L]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1,
      abs_of_nonpos (by linarith only [hf.1]), neg_sub]
    calc
      _ ≤ (2*(1+v^2)⁻¹)*(errorFactor k*((p*v)^2/(1+(p*v)^2))) :=
        mul_le_mul hs.2 hf.2 hf.1 (by positivity)
      _ = (2*errorFactor k*p^2)*(v^2/(1+v^2))*(1+(p*v)^2)⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := by
        have hratio := (div_le_one (show (0 : ℝ) < 1+v^2 by positivity)).2
          (show v^2 ≤ 1+v^2 by linarith)
        nth_rw 2 [← mul_one (2*errorFactor k*p^2)]
        gcongr
  have hmeas : Measurable f := by dsimp [f, shape, smoothFactor]; fun_prop
  have hfi := hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ hpoint)
  have hL : Integrable (fun v => L*shape r v) := (shape_integrable hr.1.le).const_mul L
  have hRewrite : (∫ v in Ioi 0, shape r v * smoothFactor k p x v) -
        L*(Real.pi/2) = ∫ v in Ioi 0, f v := by
    have hadd : (∫ v in Ioi 0, shape r v * smoothFactor k p x v) =
        (∫ v in Ioi 0, f v) + L*(Real.pi/2) := by
      rw [← shape_mass hr.1 hr.2, ← integral_const_mul,
        ← integral_add hfi.integrableOn hL.integrableOn]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro v _
      dsimp only [f]
      ring
    linarith only [hadd]
  change |(∫ v in Ioi 0, shape r v * smoothFactor k p x v) - L*(Real.pi/2)| ≤ _
  rw [hRewrite, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v in Ioi 0, ‖f v‖ := norm_integral_le_integral_norm f
    _ ≤ ∫ v in Ioi 0, g v := integral_mono hfi.norm.integrableOn hg.integrableOn hpoint
    _ = _ := by
      dsimp only [g]
      rw [integral_const_mul, integral_comp_mul_left_Ioi (fun v => (1+v^2)⁻¹) 0 hp]
      simp only [mul_zero, smul_eq_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
      field_simp [hp.ne']

private theorem varying_shape_integral (k : ℕ) {x₀ : ℝ} (hx₀ : x₀ < 1 / 2)
    (p r x : ℝ → ℝ) (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hp₀ : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e)
    (hx : Tendsto x (𝓝[>] 0) (𝓝 x₀))
    (hr : ∀ᶠ e in 𝓝[>] (0 : ℝ), r e ∈ Ioo 0 1) :
    Tendsto (fun e => ∫ v in Ioi 0, shape (r e) v * smoothFactor k (p e) (x e) v)
      (𝓝[>] 0) (𝓝 (((1-x₀)⁻¹)^(k+1) * (Real.pi/2))) := by
  let L := fun t : ℝ => ((1-t)⁻¹)^(k+1)*(Real.pi/2)
  let f := fun e => ∫ v in Ioi 0, shape (r e) v * smoothFactor k (p e) (x e) v
  have hLt : Tendsto (fun e => L (x e)) (𝓝[>] 0) (𝓝 (L x₀)) := by
    have hgap : 1-x₀ ≠ 0 := by linarith
    exact (((hx.const_sub 1).inv₀ hgap).pow (k+1)).mul_const _
  have hRate : Tendsto (fun e => Real.pi*errorFactor k*p e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul (Real.pi*errorFactor k)
  have hErr : Tendsto (fun e => f e - L (x e)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hRate
    filter_upwards [hx.eventually (Iio_mem_nhds hx₀), hp₀, hr] with e he hep her
    rw [Real.norm_eq_abs]
    exact varying_shape_integral_error k hep her he.le
  simpa [f,L] using hErr.add hLt

private def unscaled (k : ℕ) (p q x u : ℝ) : ℝ :=
  ((1+u^2)⁻¹)^2 * (u^2+p^2)⁻¹ * (u^2+q^2)⁻¹ * ((1+u^2-x)⁻¹)^(k+1)

private theorem normalized_cluster_integral (k : ℕ) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (x : ℝ) :
    p*q*(p+q) * (∫ u in Ioi 0, unscaled k p q x u) =
      ∫ v in Ioi 0, shape (p/q) v * smoothFactor k p x v := by
  have hq : 0 < q := hp.trans hpq
  have hc := integral_comp_mul_left_Ioi' (unscaled k p q x) 0 hp
  simp only [smul_eq_mul, mul_zero] at hc
  have hscaled :
      p*q*(p+q) * (∫ u in Ioi 0, unscaled k p q x u) =
        q*(p+q)*p^2 * (∫ v in Ioi 0, unscaled k p q x (p*v)) := by
    rw [← hc]
    ring
  rw [hscaled, ← integral_const_mul (q*(p+q)*p^2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  dsimp [unscaled, shape, smoothFactor]
  have h₁ : 0 < (p*v)^2+p^2 := by positivity
  have h₂ : 0 < (p*v)^2+q^2 := by positivity
  have h₃ : (0 : ℝ) < 1+v^2 := by positivity
  have h₄ : (0 : ℝ) < 1+(p/q*v)^2 := by positivity
  have algebra : q*(p+q)*p^2*((p*v)^2+p^2)⁻¹*((p*v)^2+q^2)⁻¹ =
      (1+p/q)*(1+v^2)⁻¹*(1+(p/q*v)^2)⁻¹ := by
    field_simp [hp.ne',hq.ne',h₁.ne',h₂.ne',h₃.ne',h₄.ne']
    ring
  calc
    _ = (q*(p+q)*p^2*((p*v)^2+p^2)⁻¹*((p*v)^2+q^2)⁻¹) *
        (((1+(p*v)^2)⁻¹)^2 * ((1+(p*v)^2-x)⁻¹)^(k+1)) := by ring
    _ = _ := by rw [algebra]

private theorem normalized_cluster_integral_limit (k : ℕ) {x₀ : ℝ} (hx₀ : x₀ < 1 / 2)
    (p q x : ℝ → ℝ) (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hx : Tendsto x (𝓝[>] 0) (𝓝 x₀))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) :
    Tendsto (fun e => p e*q e*(p e+q e) * ∫ u in Ioi 0, unscaled k (p e) (q e) (x e) u)
      (𝓝[>] 0) (𝓝 (((1-x₀)⁻¹)^(k+1) * (Real.pi/2))) := by
  have hr : ∀ᶠ e in 𝓝[>] (0 : ℝ), p e / q e ∈ Ioo 0 1 := by
    filter_upwards [hpq] with e he
    have hq : 0 < q e := he.1.trans he.2
    exact ⟨div_pos he.1 hq, (div_lt_one hq).2 he.2⟩
  refine (varying_shape_integral k hx₀ p (fun e => p e/q e) x hp
    (hpq.mono fun _ h => h.1) hx hr).congr' ?_
  filter_upwards [hpq] with e he
  exact (normalized_cluster_integral k he.1 he.2 (x e)).symm

private def depth (p : ℝ) : ℝ := 1-p^2

private def upper (p q : ℝ) : Finset ℝ := {1, depth p, depth q}

private def normalizer (p q : ℝ) : ℝ := p*q*(p+q)

private def rescaledIntegral (k : ℕ) (p q z : ℝ) : ℝ :=
  (4 / Real.pi) * (normalizer p q * ∫ u in Ioi 0, unscaled k p q z u)

private def rescaledPole (k : ℕ) (p q z : ℝ) : ℝ :=
  (depth p)⁻¹ * (depth q)⁻¹ *
    (4*((k : ℝ)+1) + (2 + 4*(depth p)⁻¹ + 4*(depth q)⁻¹)*z)

private def derivative (k : ℕ) (p q z : ℝ) : ℝ :=
  iteratedDeriv k (residual (upper p q)) z

private theorem derivative_eq (p q : ℝ) (k : ℕ) :
    NymanThreeEndpointThresholdScale.derivative p q k 1 = derivative k p q := by
  funext z
  unfold NymanThreeEndpointThresholdScale.derivative derivative
    NymanThreeEndpointThresholdScale.cluster
    NymanThreeEndpointThresholdScale.clusterDepth upper depth
  simp only [one_pow, one_mul]

private theorem balance {p q z : ℝ} (hp : 0 < p) (hpq : p < q)
    (k : ℕ) (hk : Odd k) (hz : z ∈ Ioo 0 (depth q)) :
    normalizer p q * z^(k+2) * derivative k p q z =
      (k.factorial : ℝ) * (normalizer p q * rescaledPole k p q z -
        z^(k+2) * rescaledIntegral k p q z) := by
  have hroot : z ∈ Ioo 0 (NymanThreeEndpointThresholdScale.clusterDepth q 1) := by
    simpa [NymanThreeEndpointThresholdScale.clusterDepth, depth] using hz
  have h := NymanThreeEndpointThresholdScale.scaled_balance hp hpq (e := 1) zero_lt_one k hk hroot
  have hIntegral : normalizer p q * NymanThreeEndpointThresholdScale.scaledIntegral p q k (1,z) =
      rescaledIntegral k p q z := by
    unfold NymanThreeEndpointThresholdScale.scaledIntegral rescaledIntegral
    rw [mul_left_comm]
    congr 2
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp only [NymanThreeEndpointThresholdScale.scaledKernel, unscaled, one_mul]
    ring
  have hPole : NymanThreeEndpointThresholdScale.scaledPole p q k (1,z) = rescaledPole k p q z := by
    simp [NymanThreeEndpointThresholdScale.scaledPole,
      NymanThreeEndpointThresholdScale.clusterDepth, rescaledPole, depth]
  simp only [one_pow, one_mul, hPole, derivative_eq] at h
  calc
    _ = normalizer p q * (z^(k+2) * derivative k p q z) := by ring
    _ = _ := by rw [h, ← hIntegral]; ring

private theorem tendsto_rescaledIntegral (k : ℕ) {x₀ : ℝ} (hx₀ : x₀ < 1 / 2)
    (p q x : ℝ → ℝ) (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hx : Tendsto x (𝓝[>] 0) (𝓝 x₀))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) :
    Tendsto (fun e => rescaledIntegral k (p e) (q e) (x e))
      (𝓝[>] 0) (𝓝 (((1-x₀)⁻¹)^(k+1) * 2)) := by
  have h := (normalized_cluster_integral_limit k hx₀ p q x hp hx hpq).const_mul (4/Real.pi)
  have hEq : (4 / Real.pi) * (((1-x₀)⁻¹)^(k+1) * (Real.pi/2)) =
      ((1-x₀)⁻¹)^(k+1) * 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hEq] at h
  exact h


private theorem continuousOn_derivative {p q : ℝ} (hp : 0 < p) (hpq : p < q) (k : ℕ) :
    ContinuousOn (derivative k p q) (Ioo 0 (depth q)) := by
  simpa only [derivative_eq, depth, NymanThreeEndpointThresholdScale.clusterDepth, one_pow, one_mul]
    using NymanThreeEndpointThresholdScale.continuousOn_derivative hp hpq (e := 1) zero_lt_one k

private theorem strictAntiOn_derivative {p q : ℝ} (hp : 0 < p) (hpq : p < q) (k : ℕ)
    (hk : Odd k) : StrictAntiOn (derivative k p q) (Ioo 0 (depth q)) := by
  simpa only [derivative_eq, depth, NymanThreeEndpointThresholdScale.clusterDepth, one_pow, one_mul]
    using NymanThreeEndpointThresholdScale.strictAntiOn_derivative hp hpq (e := 1) zero_lt_one k hk

private theorem tendsto_rescaledPole {x₀ : ℝ} (k : ℕ)
    (p q x : ℝ → ℝ) (hp : Tendsto p (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) (hx : Tendsto x (𝓝[>] 0) (𝓝 x₀)) :
    Tendsto (fun e => rescaledPole k (p e) (q e) (x e))
      (𝓝[>] 0) (𝓝 (4*((k : ℝ)+1) + 10*x₀)) := by
  have hdP : Tendsto (fun e => depth (p e)) (𝓝[>] 0) (𝓝 1) := by
    simpa [depth] using (hp.pow 2).const_sub 1
  have hdQ : Tendsto (fun e => depth (q e)) (𝓝[>] 0) (𝓝 1) := by
    simpa [depth] using (hq.pow 2).const_sub 1
  have hdp := hdP.inv₀ one_ne_zero
  have hdq := hdQ.inv₀ one_ne_zero
  have h := (hdp.mul hdq).mul (((((hdp.const_mul (4 : ℝ)).const_add (2 : ℝ)).add
    (hdq.const_mul (4 : ℝ))).mul hx).const_add (4*((k : ℝ)+1)))
  norm_num at h
  exact h

private theorem eventually_negative {p q : ℝ → ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e)
    (k : ℕ) (hk : Odd k) {x : ℝ} (hx : x ∈ Ioo 0 (1 / 2 : ℝ)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, x < depth (q e) ∧ derivative k (p e) (q e) x < 0 := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2.trans (by norm_num)
  have hgap := sub_pos.mpr hx1
  have hc : Tendsto (fun _ : ℝ => x) (𝓝[>] 0) (𝓝 x) := tendsto_const_nhds
  have hPole := tendsto_rescaledPole k p q (fun _ => x) hp hq hc
  have hI := tendsto_rescaledIntegral k hx.2 p q (fun _ => x) hp hc hpq
  have hn : Tendsto (fun e => normalizer (p e) (q e)) (𝓝[>] 0) (𝓝 0) := by
    simpa [normalizer] using (hp.mul hq).mul (hp.add hq)
  have hlim := (hn.mul hPole).sub (hI.const_mul (x^(k+2)))
  have hneg : (0 : ℝ)*(4*((k : ℝ)+1)+10*x) -
      x^(k+2)*(((1-x)⁻¹)^(k+1)*2) < 0 := by
    rw [zero_mul, zero_sub, neg_lt_zero]
    positivity
  have hdepth : Tendsto (fun e => depth (q e)) (𝓝[>] 0) (𝓝 1) := by
    simpa [depth] using (hq.pow 2).const_sub 1
  filter_upwards [hpq, hdepth.eventually (Ioi_mem_nhds hx1), hlim.eventually (Iio_mem_nhds hneg)]
    with e he hd hs
  refine ⟨hd, ?_⟩
  have hqe := he.1.trans he.2
  have hpe : 0 < p e := he.1
  have hnpq : 0 < normalizer (p e) (q e) := by unfold normalizer; positivity
  have hb := balance he.1 he.2 k hk ⟨hx0, hd⟩
  by_contra! h
  have hn' : 0 ≤ normalizer (p e) (q e)*x^(k+2)*derivative k (p e) (q e) x :=
    mul_nonneg (by positivity) h
  rw [hb] at hn'
  exact (not_lt_of_ge hn') (mul_neg_of_pos_of_neg (by positivity) hs)

private theorem eventually_positive {p q : ℝ → ℝ}
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e)
    (k : ℕ) (hk : Odd k) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, p e*q e < depth (q e) ∧
      0 < derivative k (p e) (q e) (p e*q e) := by
  let x := fun e => p e*q e
  have hx : Tendsto x (𝓝[>] 0) (𝓝 0) := by simpa [x] using hp.mul hq
  have hPole := tendsto_rescaledPole k p q x hp hq hx
  have hI := tendsto_rescaledIntegral k (x₀ := 0) (by norm_num) p q x hp hx hpq
  have hratio : Tendsto (fun e => (x e)^(k+2)/normalizer (p e) (q e)) (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun e => p e^(k+1)*q e^k) (𝓝[>] 0) (𝓝 0) := by
      have hknz : k ≠ 0 := by obtain ⟨r, hr⟩ := hk; omega
      simpa [zero_pow (by omega : k+1 ≠ 0), zero_pow hknz] using (hp.pow (k+1)).mul (hq.pow k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [hpq] with e he
      have hqe := he.1.trans he.2
      have hpe : 0 < p e := he.1
      unfold x normalizer
      positivity
    · filter_upwards [hpq] with e he
      have hqe := he.1.trans he.2
      have hpe : 0 < p e := he.1
      have hne : p e*q e*(p e+q e) ≠ 0 := by positivity
      have hsum : 0 < p e+q e := by positivity
      have hpow : (x e)^(k+2)/normalizer (p e) (q e) =
          p e^(k+1)*q e^k*(q e/(p e+q e)) := by
        unfold x normalizer
        rw [mul_pow, show k+2 = (k+1)+1 by omega, pow_succ (p e), pow_succ (q e), pow_succ (q e) k]
        field_simp [he.1.ne', hqe.ne', hsum.ne', hne]
      rw [hpow]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one hsum).2 (by linarith [he.1]))
  have hlim := hPole.sub (hratio.mul hI)
  have hpos : 0 < (4*((k : ℝ)+1)+10*0) - 0*((1-(0 : ℝ))⁻¹ ^ (k+1)*2) := by
    norm_num
    positivity
  have hdepth : Tendsto (fun e => depth (q e)) (𝓝[>] 0) (𝓝 1) := by
    simpa [depth] using (hq.pow 2).const_sub 1
  filter_upwards [hpq, hx.eventually_lt hdepth zero_lt_one, hlim.eventually (Ioi_mem_nhds hpos)]
    with e he hd hs
  refine ⟨hd, ?_⟩
  have hqe := he.1.trans he.2
  have hpe : 0 < p e := he.1
  have hxpos : 0 < x e := by unfold x; positivity
  have hn : 0 < normalizer (p e) (q e) := by unfold normalizer; positivity
  have hb := balance he.1 he.2 k hk ⟨hxpos, hd⟩
  have hs' : 0 < rescaledPole k (p e) (q e) (x e) -
      (x e)^(k+2)/normalizer (p e) (q e)*rescaledIntegral k (p e) (q e) (x e) := hs
  have hrewrite :
      normalizer (p e) (q e) * rescaledPole k (p e) (q e) (x e) -
        (x e)^(k+2) * rescaledIntegral k (p e) (q e) (x e) =
      normalizer (p e) (q e) * (rescaledPole k (p e) (q e) (x e) -
        (x e)^(k+2)/normalizer (p e) (q e)*rescaledIntegral k (p e) (q e) (x e)) := by
    field_simp [hn.ne']
  rw [hrewrite] at hb
  by_contra! h
  have hder : normalizer (p e) (q e)*(x e)^(k+2)*derivative k (p e) (q e) (x e) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  rw [hb] at hder
  exact (not_lt_of_ge hder) (mul_pos (by positivity) (mul_pos hn hs'))

private theorem inner_gap_tendsto {p q : ℝ → ℝ} (hq : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hpq : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) :
    Tendsto p (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero' (hpq.mono fun _ h => h.1.le) (hpq.mono fun _ h => h.2.le) hq

/-- For arbitrary ordered endpoint gaps shrinking to zero, the odd-order residual derivative
eventually has a unique zero below all three upper nodes. -/
theorem eventually_unique_varying_threshold (k : ℕ) :
    let D := fun (p q z : ℝ) =>
      iteratedDeriv k (residual ({1, 1-p^2, 1-q^2} : Finset ℝ)) z
    ∀ (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) → Odd k →
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃! z : ℝ, z ∈ Ioo 0 (1-(q e)^2) ∧ D (p e) (q e) z = 0 := by
  dsimp only
  intro p q hq hpq hk
  have hp := inner_gap_tendsto hq hpq
  let y : ℝ := 1/4
  have hy : y ∈ Ioo 0 (1 / 2 : ℝ) := by norm_num [y]
  have htr : Tendsto (fun e => p e*q e) (𝓝[>] 0) (𝓝 0) := by simpa using hp.mul hq
  have hlt := htr.eventually (Iio_mem_nhds hy.1)
  filter_upwards [hpq, hlt, eventually_positive hp hq hpq k hk,
    eventually_negative hp hq hpq k hk hy] with e he hxy hpos hneg
  have hx0 : 0 < p e*q e := mul_pos he.1 (he.1.trans he.2)
  have hsub : Icc (p e*q e) y ⊆ Ioo 0 (depth (q e)) :=
    fun _ hz => ⟨hx0.trans_le hz.1, hz.2.trans_lt hneg.1⟩
  have hxy' : p e*q e ≤ y := (show p e*q e < y from hxy).le
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxy'
    ((continuousOn_derivative he.1 he.2 k).mono hsub)
    (show (0 : ℝ) ∈ Icc (derivative k (p e) (q e) y) (derivative k (p e) (q e) (p e*q e))
      from ⟨hneg.2.le, hpos.2.le⟩)
  refine ⟨z, ⟨hsub hz, hz0⟩, fun w hw => ?_⟩
  exact (strictAntiOn_derivative he.1 he.2 k hk).injOn hw.1 (hsub hz) (hw.2.trans hz0.symm)

/-- Normalize the threshold by the product of the two square-root gaps and their sum.
The scaled power has a limit for arbitrary ordered rates of approach to the endpoint. -/
theorem varying_threshold_scale (k : ℕ) :
    let D := fun (p q z : ℝ) =>
      iteratedDeriv k (residual ({1, 1-p^2, 1-q^2} : Finset ℝ)) z
    ∀ (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) → Odd k → ∀ z : ℝ → ℝ,
    (∀ᶠ e : ℝ in 𝓝[>] 0, z e ∈ Ioo 0 (1-(q e)^2) ∧ D (p e) (q e) (z e) = 0) →
    Tendsto (fun e : ℝ => (z e)^(k+2)/(p e*q e*(p e+q e))) (𝓝[>] 0)
      (𝓝 (2*((k : ℝ)+1))) := by
  dsimp only
  intro p q hq hpq hk z hz
  have hp := inner_gap_tendsto hq hpq
  have hz' : ∀ᶠ e : ℝ in 𝓝[>] 0,
      z e ∈ Ioo 0 (depth (q e)) ∧ derivative k (p e) (q e) (z e) = 0 := hz
  have hz0 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun x hx => hz'.mono (fun _ h => hx.trans h.1.1), fun x hx => ?_⟩
    let y := min (x/2) (1/4)
    have hy : y ∈ Ioo 0 (1 / 2 : ℝ) :=
      ⟨lt_min (half_pos hx) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hyx : y < x := (min_le_left _ _).trans_lt (by linarith)
    filter_upwards [hpq, hz', eventually_negative hp hq hpq k hk hy] with e he hr hneg
    apply lt_trans _ hyx
    by_contra! hle
    have h := (strictAntiOn_derivative he.1 he.2 k hk).antitoneOn ⟨hy.1, hneg.1⟩ hr.1 hle
    rw [hr.2] at h
    exact (not_lt_of_ge h) hneg.2
  have hP : Tendsto (fun e => rescaledPole k (p e) (q e) (z e)) (𝓝[>] 0)
      (𝓝 (4*((k : ℝ)+1))) := by simpa using tendsto_rescaledPole k p q z hp hq hz0
  have hI : Tendsto (fun e => rescaledIntegral k (p e) (q e) (z e)) (𝓝[>] 0) (𝓝 2) := by
    simpa using tendsto_rescaledIntegral k (x₀ := 0) (by norm_num) p q z hp hz0 hpq
  have hlim := hP.div hI (show (2 : ℝ) ≠ 0 by norm_num)
  rw [show (4*((k : ℝ)+1))/2 = 2*((k : ℝ)+1) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpq, hz', hI.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2))]
    with e he hr heI
  have hp' : 0 < rescaledIntegral k (p e) (q e) (z e) := heI
  have hqp : 0 < q e := he.1.trans he.2
  have hn : 0 < normalizer (p e) (q e) :=
    mul_pos (mul_pos he.1 hqp) (add_pos he.1 hqp)
  have h := balance he.1 he.2 k hk hr.1
  rw [hr.2, mul_zero] at h
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hbal := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hfac)
  change rescaledPole k (p e) (q e) (z e) / rescaledIntegral k (p e) (q e) (z e) =
    (z e)^(k+2)/normalizer (p e) (q e)
  rw [div_eq_div_iff hp'.ne' hn.ne', mul_comm (rescaledPole k (p e) (q e) (z e))]
  exact hbal

end D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
