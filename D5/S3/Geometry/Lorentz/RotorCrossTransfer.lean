/- GID: D5/S3/Geometry/Lorentz/RotorCrossTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/RotorCrossTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp finite-size cross-transfer bracket for a planar bound rotor. -/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real Set intervalIntegral

namespace D5.S3.Geometry.Lorentz.RotorCrossTransfer

def formFactor (k : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * π), sin (2 * θ) ^ 2 *
    (cos (k * cos θ) + sinc (k * cos θ))) / (2 * π)

private theorem nonneg_right {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hzero : f 0 = 0) (hg : ∀ x ≥ 0, 0 ≤ g x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hf y).deriv]
        exact hg y (interior_subset hy))
  simpa only [hzero] using hm (by simp : (0 : ℝ) ∈ Ici 0) (by simpa only [mem_Ici] using hx) hx

private def p₂ (x : ℝ) := 1 - x ^ 2 / 2
private def p₄ (x : ℝ) := p₂ x + x ^ 4 / 24
private def p₆ (x : ℝ) := p₄ x - x ^ 6 / 720

private theorem cos_le_p₄ (x : ℝ) : cos x ≤ p₄ x := by
  have h (y : ℝ) (hy : 0 ≤ y) : 0 ≤ p₄ y - cos y := by
    apply nonneg_right (g := fun z => -z + z ^ 3 / 6 + sin z) _ (by simp [p₄, p₂]) _ hy
    · intro z
      unfold p₄ p₂
      convert (((hasDerivAt_const z (1 : ℝ)).sub (((hasDerivAt_id z).pow 2).div_const 2)).add
        (((hasDerivAt_id z).pow 4).div_const 24)).sub (hasDerivAt_cos z) using 1 <;> first
        | rfl
        | (funext u; (try simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id_eq]); ring)
        | ((try simp only [id_eq]); ring)
    · intro z hz
      apply nonneg_right (g := fun v => cos v - p₂ v) _ (by simp) _ hz
      · intro v
        unfold p₂
        convert (((hasDerivAt_id v).neg).add (((hasDerivAt_id v).pow 3).div_const 6)).add
          (hasDerivAt_sin v) using 1 <;> first
        | rfl
        | (funext u; (try simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id_eq]); ring)
        | ((try simp only [id_eq]); ring)
      · intro v _
        exact sub_nonneg.mpr (one_sub_sq_div_two_le_cos (x := v))
  by_cases hx : 0 ≤ x
  · exact sub_nonneg.mp (h x hx)
  · have H := sub_nonneg.mp (h (-x) (by linarith))
    unfold p₄ p₂ at H ⊢
    rw [cos_neg] at H
    nlinarith only [H]

private theorem p₆_le_cos (x : ℝ) : p₆ x ≤ cos x := by
  have h (y : ℝ) (hy : 0 ≤ y) : 0 ≤ cos y - p₆ y := by
    apply nonneg_right (g := fun z => -sin z + z - z ^ 3 / 6 + z ^ 5 / 120) _
      (by simp [p₆, p₄, p₂]) _ hy
    · intro z
      unfold p₆ p₄ p₂
      convert (hasDerivAt_cos z).sub
        ((((hasDerivAt_const z (1 : ℝ)).sub (((hasDerivAt_id z).pow 2).div_const 2)).add
          (((hasDerivAt_id z).pow 4).div_const 24)).sub
          (((hasDerivAt_id z).pow 6).div_const 720)) using 1 <;> first
        | rfl
        | (funext u; (try simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id_eq]); ring)
        | ((try simp only [id_eq]); ring)
    · intro z hz
      apply nonneg_right (g := fun v => p₄ v - cos v) _ (by simp) _ hz
      · intro v
        unfold p₄ p₂
        convert ((((hasDerivAt_sin v).neg).add (hasDerivAt_id v)).sub
          (((hasDerivAt_id v).pow 3).div_const 6)).add
          (((hasDerivAt_id v).pow 5).div_const 120) using 1 <;> first
        | rfl
        | (funext u; (try simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply, id_eq]); ring)
        | ((try simp only [id_eq]); ring)
      · intro v _
        exact sub_nonneg.mpr (cos_le_p₄ v)
  by_cases hx : 0 ≤ x
  · exact sub_nonneg.mp (h x hx)
  · have H := sub_nonneg.mp (h (-x) (by linarith))
    unfold p₆ p₄ p₂ at H ⊢
    rw [cos_neg] at H
    nlinarith only [H]

private theorem sinc_eq_integral (x : ℝ) :
    sinc x = ∫ s in (0 : ℝ)..1, cos (s * x) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinc_of_ne_zero hx]
    have h (s : ℝ) : HasDerivAt (fun v => sin (v * x) / x) (cos (s * x)) s := by
      convert (((hasDerivAt_sin (s * x)).comp s ((hasDerivAt_id s).mul_const x)).div_const x)
        using 1 <;> first | (funext v; simp [mul_comm]) | field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun s _ => h s) (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp

private theorem kernel_bounds (x : ℝ) :
    2 - (2 / 3) * x ^ 2 ≤ cos x + sinc x ∧
    cos x + sinc x ≤ 2 - (2 / 3) * x ^ 2 + x ^ 4 / 20 ∧
    2 - (2 / 3) * x ^ 2 + x ^ 4 / 20 - x ^ 6 / 630 ≤ cos x + sinc x := by
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hc : IntervalIntegrable (fun s : ℝ => cos (s * x)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have h₂ := integral_mono_on h0 (Continuous.intervalIntegrable (by unfold p₂; fun_prop) 0 1) hc
    (fun s _ => show p₂ (s*x) ≤ cos (s*x) from one_sub_sq_div_two_le_cos)
  have h₄ := integral_mono_on h0 hc (Continuous.intervalIntegrable (by unfold p₄ p₂; fun_prop) 0 1)
    (fun s _ => cos_le_p₄ (s*x))
  have h₆ := integral_mono_on h0 (Continuous.intervalIntegrable (by unfold p₆ p₄ p₂; fun_prop) 0 1) hc
    (fun s _ => p₆_le_cos (s*x))
  rw [← sinc_eq_integral] at h₂ h₄ h₆
  have P (j : ℕ) : (∫ s in (0 : ℝ)..1, (s*x)^j) = x^j / (j+1 : ℕ) := by
    simp [mul_pow, integral_pow, div_eq_mul_inv, mul_comm]
  have eval₂ : (∫ s in (0 : ℝ)..1, p₂ (s*x)) = 1 - x^2/6 := by
    unfold p₂
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1),
      integral_div, P 2]
    norm_num
    ring
  have eval₄ : (∫ s in (0 : ℝ)..1, p₄ (s*x)) = 1 - x^2/6 + x^4/120 := by
    unfold p₄
    rw [integral_add (Continuous.intervalIntegrable (by unfold p₂; fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), eval₂, integral_div, P 4]
    norm_num
    ring
  have eval₆ : (∫ s in (0 : ℝ)..1, p₆ (s*x)) = 1 - x^2/6 + x^4/120 - x^6/5040 := by
    unfold p₆
    rw [integral_sub (Continuous.intervalIntegrable (by unfold p₄ p₂; fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), eval₄, integral_div, P 6]
    norm_num
    ring
  rw [eval₂] at h₂
  rw [eval₄] at h₄
  rw [eval₆] at h₆
  have c₂ := one_sub_sq_div_two_le_cos (x := x)
  have c₄ := cos_le_p₄ x
  have c₆ := p₆_le_cos x
  unfold p₆ p₄ p₂ at c₄ c₆
  constructor
  · linarith only [h₂, c₂]
  constructor
  · linarith only [h₄, c₄]
  · linarith only [h₆, c₆]

private def moment (j : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * π), sin (2 * θ) ^ 2 * cos θ ^ j) / (2 * π)

private theorem moment_values :
    moment 0 = 1/2 ∧ moment 2 = 1/4 ∧ moment 4 = 5/32 ∧ moment 6 = 7/64 := by
  let p (j : ℕ) : ℝ := ∫ θ in (0 : ℝ)..(2 * π), cos θ ^ j
  have recur (j : ℕ) : p (j+2) = ((j+1 : ℕ) : ℝ) / ((j+2 : ℕ) : ℝ) * p j := by
    change (∫ θ in (0 : ℝ)..(2*π), cos θ ^ (j+2)) = _
    rw [integral_cos_pow]
    simp [p, mul_comm π 2]
  have p₀ : p 0 = 2*π := by simp [p]
  have p₂ : p 2 = π := by
    convert recur 0 using 1 <;> norm_num [p₀] <;> ring
  have p₄ : p 4 = 3*π/4 := by
    convert recur 2 using 1 <;> norm_num [p₂] <;> ring
  have p₆ : p 6 = 5*π/8 := by
    convert recur 4 using 1 <;> norm_num [p₄] <;> ring
  have p₈ : p 8 = 35*π/64 := by
    convert recur 6 using 1 <;> norm_num [p₆] <;> ring
  have p₁₀ : p 10 = 63*π/128 := by
    convert recur 8 using 1 <;> norm_num [p₈] <;> ring
  have m (j : ℕ) : moment j = 4*(p (j+2)-p (j+4))/(2*π) := by
    unfold moment
    congr 1
    have eq (θ : ℝ) : sin (2*θ)^2 * cos θ^j =
        4*(cos θ^(j+2)-cos θ^(j+4)) := by
      rw [sin_two_mul θ, mul_pow, mul_pow, sin_sq θ]
      simp only [pow_add] <;> ring
    simp_rw [eq]
    rw [integral_const_mul, integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 _)
      (Continuous.intervalIntegrable (by fun_prop) 0 _)]
  have hp := Real.pi_ne_zero
  rw [m 0, m 2, m 4, m 6]
  change 4*(p 2-p 4)/(2*π) = 1/2 ∧ 4*(p 4-p 6)/(2*π) = 1/4 ∧
    4*(p 6-p 8)/(2*π) = 5/32 ∧ 4*(p 8-p 10)/(2*π) = 7/64
  rw [p₂, p₄, p₆, p₈, p₁₀]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

private def responseMoment (j : ℕ) (k : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * π), sin (2 * θ) ^ 2 * (k * cos θ) ^ j) / (2 * π)

private theorem responseMoment_mul (j : ℕ) (k : ℝ) :
    responseMoment j k = k^j * moment j := by
  unfold responseMoment moment
  simp_rw [mul_pow, mul_left_comm (sin (_ * _) ^ 2) (k ^ j)]
  rw [integral_const_mul]
  ring

private theorem transfer_bounds (k : ℝ) :
    1 - k^2/6 ≤ formFactor k ∧
    formFactor k ≤ 1 - k^2/6 + k^4/128 ∧
    1 - k^2/6 + k^4/128 - k^6/5760 ≤ formFactor k := by
  let avg (f : ℝ → ℝ) : ℝ := (∫ θ in (0 : ℝ)..(2 * π), f θ) / (2 * π)
  let g (j : ℕ) (θ : ℝ) := sin (2*θ)^2 * (k * cos θ)^j
  have gc (j : ℕ) : Continuous (g j) := by dsimp [g]; fun_prop
  have avgAdd {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) :
      avg (fun x => f x + h x) = avg f + avg h := by
    dsimp [avg]
    rw [integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _), add_div]
  have avgSub {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) :
      avg (fun x => f x - h x) = avg f - avg h := by
    dsimp [avg]
    rw [integral_sub (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _), sub_div]
  have avgScale (a : ℝ) (f : ℝ → ℝ) : avg (fun x => a * f x) = a * avg f := by
    dsimp [avg]
    rw [integral_const_mul]
    ring
  have avgLe {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (hle : ∀ x, f x ≤ h x) :
      avg f ≤ avg h := by
    dsimp [avg]
    exact div_le_div_of_nonneg_right
      (integral_mono_on (by positivity) (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _)
        (fun x _ => hle x)) (by positivity)
  let low (θ : ℝ) := 2*g 0 θ - (2/3)*g 2 θ
  let up (θ : ℝ) := low θ + (1/20)*g 4 θ
  let rest (θ : ℝ) := up θ - (1/630)*g 6 θ
  let kernel (θ : ℝ) := sin (2*θ)^2 * (cos (k*cos θ) + sinc (k*cos θ))
  have hlow : Continuous low := (continuous_const.mul (gc 0)).sub (continuous_const.mul (gc 2))
  have hup : Continuous up := hlow.add (continuous_const.mul (gc 4))
  have hrest : Continuous rest := hup.sub (continuous_const.mul (gc 6))
  have hk : Continuous kernel := (by dsimp [kernel]; fun_prop (disch := exact continuous_sinc))
  have h₁ := avgLe hlow hk (fun θ => by
    dsimp [low, kernel, g]
    nlinarith only [mul_le_mul_of_nonneg_left (kernel_bounds (k*cos θ)).1 (sq_nonneg (sin (2*θ)))])
  have h₂ := avgLe hk hup (fun θ => by
    dsimp [up, low, kernel, g]
    nlinarith only [mul_le_mul_of_nonneg_left (kernel_bounds (k*cos θ)).2.1 (sq_nonneg (sin (2*θ)))])
  have h₃ := avgLe hrest hk (fun θ => by
    dsimp [rest, up, low, kernel, g]
    nlinarith only [mul_le_mul_of_nonneg_left (kernel_bounds (k*cos θ)).2.2 (sq_nonneg (sin (2*θ)))])
  obtain ⟨v₀, v₂, v₄, v₆⟩ := moment_values
  have L : avg low = 1-k^2/6 := by
    dsimp [low]
    rw [avgSub (f := fun x => 2 * g 0 x) (h := fun x => (2/3) * g 2 x)
      (continuous_const.mul (gc 0)) (continuous_const.mul (gc 2)), avgScale, avgScale]
    change 2*responseMoment 0 k - (2/3)*responseMoment 2 k = _
    rw [responseMoment_mul, responseMoment_mul, v₀, v₂]
    ring
  have U : avg up = 1-k^2/6+k^4/128 := by
    dsimp [up]
    rw [avgAdd (h := fun x => (1/20)*g 4 x) hlow (continuous_const.mul (gc 4)), avgScale, L]
    change 1-k^2/6 + (1/20)*responseMoment 4 k = _
    rw [responseMoment_mul, v₄]
    ring
  have E : avg rest = 1-k^2/6+k^4/128-k^6/5760 := by
    dsimp [rest]
    rw [avgSub (h := fun x => (1/630)*g 6 x) hup (continuous_const.mul (gc 6)), avgScale, U]
    change 1-k^2/6+k^4/128 - (1/630)*responseMoment 6 k = _
    rw [responseMoment_mul, v₆]
    ring
  unfold formFactor
  exact ⟨by simpa only [L, avg, kernel] using h₁, by simpa only [U, avg, kernel] using h₂,
    by simpa only [E, avg, kernel] using h₃⟩

/-- The quartic upper error is globally valid and its coefficient is sharp. -/
theorem formFactor_sharp :
    (∀ k : ℝ, 0 ≤ formFactor k - 1 + k^2/6 ∧ formFactor k - 1 + k^2/6 ≤ k^4/128) ∧
    (∀ C : ℝ, (∀ k : ℝ, formFactor k - 1 + k^2/6 ≤ C*k^4) → 1/128 ≤ C) := by
  constructor
  · intro k
    obtain ⟨hl, hu, _⟩ := transfer_bounds k
    constructor <;> linarith
  · intro C h
    by_contra! hc
    let δ : ℝ := 1/128 - C
    have hδ : 0 < δ := sub_pos.mpr hc
    let k := min δ 1
    have hk : 0 < k := lt_min hδ zero_lt_one
    have hkδ : k ≤ δ := min_le_left _ _
    have hk1 : k ≤ 1 := min_le_right _ _
    have hk4 : 0 < k^4 := pow_pos hk _
    have hk₂ : k^2 ≤ δ := (by nlinarith only [mul_nonneg hk.le (sub_nonneg.mpr hk1), hkδ])
    have hsmall : k^2/5760 < δ := by linarith
    have hmul := mul_lt_mul_of_pos_right hsmall hk4
    have H := (transfer_bounds k).2.2
    have K := h k
    dsimp [δ] at hmul
    nlinarith only [H, K, hmul]

end D5.S3.Geometry.Lorentz.RotorCrossTransfer
