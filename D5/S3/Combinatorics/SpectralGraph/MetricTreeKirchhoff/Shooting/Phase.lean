/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Shooting/Phase
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Phase. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.Basic

noncomputable section

open Set

namespace Pineda42339

abbrev State := ℝ × ℝ

def rotate (h : ℝ) (z : State) : State :=
  (Real.cos h * z.1 - Real.sin h * z.2,
   Real.sin h * z.1 + Real.cos h * z.2)

def shear (a : ℝ) (z : State) : State :=
  (z.1, z.2 + a * z.1)

def step (h a : ℝ) (z : State) : State :=
  shear a (rotate h z)

def shoot : List (ℝ × ℝ) → State → State
  | [], z => z
  | (h, a) :: xs, z => shoot xs (step h a z)

lemma rotate_norm_sq (h : ℝ) (z : State) :
    (rotate h z).1 ^ 2 + (rotate h z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  dsimp [rotate]
  have htrig : Real.sin h ^ 2 + Real.cos h ^ 2 = 1 := Real.sin_sq_add_cos_sq h
  nlinarith [sq_nonneg (Real.cos h * z.1 - Real.sin h * z.2),
    sq_nonneg (Real.sin h * z.1 + Real.cos h * z.2)]

lemma rotate_ne_zero (h : ℝ) {z : State} (hz : z ≠ (0, 0)) :
    rotate h z ≠ (0, 0) := by
  intro hzero
  have hnorm := rotate_norm_sq h z
  rw [hzero] at hnorm
  have : z.1 ^ 2 + z.2 ^ 2 = 0 := by simpa using hnorm.symm
  have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  exact hz (Prod.ext h1 h2)

lemma shear_ne_zero (a : ℝ) {z : State} (hz : z ≠ (0, 0)) :
    shear a z ≠ (0, 0) := by
  intro hzero
  have h1 : z.1 = 0 := by simpa [shear] using congrArg Prod.fst hzero
  have h2 : z.2 = 0 := by
    have := congrArg Prod.snd hzero
    simpa [shear, h1] using this
  exact hz (Prod.ext h1 h2)

lemma step_ne_zero (h a : ℝ) {z : State} (hz : z ≠ (0, 0)) :
    step h a z ≠ (0, 0) := shear_ne_zero a (rotate_ne_zero h hz)

lemma shoot_ne_zero (ops : List (ℝ × ℝ)) {z : State} (hz : z ≠ (0, 0)) :
    shoot ops z ≠ (0, 0) := by
  induction ops generalizing z with
  | nil => simpa [shoot] using hz
  | cons op ops ih =>
      rcases op with ⟨h, a⟩
      simpa [shoot] using ih (z := step h a z) (step_ne_zero h a hz)

lemma shear_coordinates (a θ : ℝ) :
    (shear a (Real.cos θ, Real.sin θ)).1 = Real.cos θ ∧
    (shear a (Real.cos θ, Real.sin θ)).2 = Real.sin θ + a * Real.cos θ := by
  simp [shear]

lemma shear_dot_det (a θ : ℝ) :
    (Real.cos θ) * (shear a (Real.cos θ, Real.sin θ)).1 +
        (Real.sin θ) * (shear a (Real.cos θ, Real.sin θ)).2 =
      1 + a * Real.cos θ * Real.sin θ ∧
    (Real.cos θ) * (shear a (Real.cos θ, Real.sin θ)).2 -
        (Real.sin θ) * (shear a (Real.cos θ, Real.sin θ)).1 =
      a * Real.cos θ ^ 2 := by
  constructor
  · simp [shear]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · simp [shear]
    ring

def shearDot (a θ : ℝ) : ℝ := 1 + a * Real.cos θ * Real.sin θ
def shearDet (a θ : ℝ) : ℝ := a * Real.cos θ ^ 2
def shearRadius (a θ : ℝ) : ℝ := √(shearDot a θ ^ 2 + shearDet a θ ^ 2)

/-- The real lift of the shear's change of angle. -/
def increment (a θ : ℝ) : ℝ :=
  2 * Real.arctan (shearDet a θ / (shearRadius a θ + shearDot a θ))

lemma shearRadius_sq (a θ : ℝ) :
    shearRadius a θ ^ 2 = shearDot a θ ^ 2 + shearDet a θ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma shearDot_eq_one_of_det_eq_zero {a θ : ℝ} (h : shearDet a θ = 0) :
    shearDot a θ = 1 := by
  unfold shearDet at h
  rcases mul_eq_zero.mp h with ha | hc
  · simp [shearDot, ha]
  · have hz : Real.cos θ = 0 := by nlinarith [hc]
    simp [shearDot, hz]

lemma shearRadius_add_dot_pos (a θ : ℝ) : 0 < shearRadius a θ + shearDot a θ := by
  have hR : 0 ≤ shearRadius a θ := Real.sqrt_nonneg _
  have hR2 := shearRadius_sq a θ
  by_cases hw : shearDet a θ = 0
  · rw [shearDot_eq_one_of_det_eq_zero hw]
    linarith
  · by_contra! h
    have hle : shearRadius a θ ≤ -shearDot a θ := by linarith
    have hs : shearRadius a θ ^ 2 ≤ (-shearDot a θ) ^ 2 :=
      pow_le_pow_left₀ hR hle 2
    nlinarith [sq_pos_of_ne_zero hw]

lemma shearRadius_pos (a θ : ℝ) : 0 < shearRadius a θ := by
  have hR : 0 ≤ shearRadius a θ := Real.sqrt_nonneg _
  by_contra! h
  have hz : shearRadius a θ = 0 := le_antisymm h hR
  have hs := shearRadius_sq a θ
  rw [hz] at hs
  have hd : shearDot a θ = 0 := by
    nlinarith [sq_nonneg (shearDot a θ), sq_nonneg (shearDet a θ)]
  linarith [shearRadius_add_dot_pos a θ]

theorem continuous_increment : Continuous (fun p : ℝ × ℝ => increment p.1 p.2) := by
  unfold increment
  apply continuous_const.mul
  apply Real.continuous_arctan.comp
  apply Continuous.div
  · unfold shearDet
    fun_prop
  · unfold shearRadius shearDot shearDet
    fun_prop
  · intro p
    exact (shearRadius_add_dot_pos p.1 p.2).ne'

theorem increment_nonneg {a θ : ℝ} (ha : 0 ≤ a) : 0 ≤ increment a θ := by
  unfold increment
  exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr
    (div_nonneg (mul_nonneg ha (sq_nonneg _)) (shearRadius_add_dot_pos a θ).le))

theorem increment_lt_pi (a θ : ℝ) : increment a θ < Real.pi := by
  unfold increment
  linarith [Real.arctan_lt_pi_div_two
    (shearDet a θ / (shearRadius a θ + shearDot a θ))]

theorem increment_pos {a θ : ℝ} (ha : 0 < a) (hc : Real.cos θ ≠ 0) :
    0 < increment a θ := by
  unfold increment
  exact mul_pos (by norm_num) (Real.arctan_pos.mpr
    (div_pos (mul_pos ha (sq_pos_of_ne_zero hc)) (shearRadius_add_dot_pos a θ)))

@[simp] theorem increment_zero (θ : ℝ) : increment 0 θ = 0 := by
  simp [increment, shearDet]

theorem increment_eq_zero_of_cos_eq_zero {a θ : ℝ} (hc : Real.cos θ = 0) :
    increment a θ = 0 := by
  simp [increment, shearDet, hc]

private lemma half_angle (d w r : ℝ) (hp : 0 < r + d)
    (hsq : r ^ 2 = d ^ 2 + w ^ 2) :
    r * Real.cos (2 * Real.arctan (w / (r + d))) = d ∧
    r * Real.sin (2 * Real.arctan (w / (r + d))) = w := by
  let t := w / (r + d)
  have hq : 0 < 1 + t ^ 2 := by positivity
  have hs : (√(1 + t ^ 2)) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hq.le
  have hn : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have ht : t * (r + d) = w := div_mul_cancel₀ w hp.ne'
  have hid : (1 + t ^ 2) * (r + d) = 2 * r := by
    apply (mul_right_cancel₀ hp.ne')
    calc
      (1 + t ^ 2) * (r + d) * (r + d) = (r + d) ^ 2 + (t * (r + d)) ^ 2 := by ring
      _ = (2 * r) * (r + d) := by rw [ht]; linear_combination -hsq
  have hc : r * (2 - (1 + t ^ 2)) = d * (1 + t ^ 2) := by
    calc
      r * (2 - (1 + t ^ 2)) = 2 * r - r * (1 + t ^ 2) := by ring
      _ = d * (1 + t ^ 2) := by rw [← hid]; ring
  have hsin : r * (2 * t) = w * (1 + t ^ 2) := by
    calc
      r * (2 * t) = (2 * r) * t := by ring
      _ = w * (1 + t ^ 2) := by rw [← hid, mul_assoc, mul_comm (r + d), ht]; ring
  change r * Real.cos (2 * Real.arctan t) = d ∧ r * Real.sin (2 * Real.arctan t) = w
  constructor
  · rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hs]
    field_simp [hq.ne']
    linear_combination hc
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    field_simp [hn]
    rw [hs]
    linear_combination hsin

def polar (r θ : ℝ) : State := (r * Real.cos θ, r * Real.sin θ)

theorem rotate_polar (h r θ : ℝ) : rotate h (polar r θ) = polar r (θ + h) := by
  apply Prod.ext
  · simp only [rotate, polar, Real.cos_add]
    ring
  · simp only [rotate, polar, Real.sin_add]
    ring

theorem shear_polar (a r θ : ℝ) :
    shear a (polar r θ) = polar (r * shearRadius a θ) (θ + increment a θ) := by
  obtain ⟨hc, hs⟩ := half_angle (shearDot a θ) (shearDet a θ) (shearRadius a θ)
    (shearRadius_add_dot_pos a θ) (shearRadius_sq a θ)
  change shearRadius a θ * Real.cos (increment a θ) = shearDot a θ at hc
  change shearRadius a θ * Real.sin (increment a θ) = shearDet a θ at hs
  apply Prod.ext
  · simp only [shear, polar, Real.cos_add]
    calc
      r * Real.cos θ = r * (Real.cos θ * shearDot a θ - Real.sin θ * shearDet a θ) := by
        unfold shearDot shearDet
        ring
      _ = _ := by rw [← hc, ← hs]; ring
  · simp only [shear, polar, Real.sin_add]
    calc
      r * Real.sin θ + a * (r * Real.cos θ) =
          r * (Real.sin θ * shearDot a θ + Real.cos θ * shearDet a θ) := by
        unfold shearDot shearDet
        linear_combination -(r * a * Real.cos θ) * (Real.sin_sq_add_cos_sq θ)
      _ = _ := by rw [← hc, ← hs]; ring

theorem cos_add_increment (a θ : ℝ) :
    shearRadius a θ * Real.cos (θ + increment a θ) = Real.cos θ := by
  simpa [shear, polar] using (congrArg Prod.fst (shear_polar a 1 θ)).symm

/-- Along the shear homotopy, the first coordinate keeps its sign, or the angular
increment is zero. Thus the real lift never crosses a cosine zero. -/
theorem shear_no_cos_zero_between {a θ φ : ℝ} (ha : 0 ≤ a) (hc : Real.cos θ ≠ 0)
    (hφ : φ ∈ Icc θ (θ + increment a θ)) : Real.cos φ ≠ 0 := by
  have hcont : Continuous (fun b : ℝ => θ + increment b θ) :=
    continuous_const.add (continuous_increment.comp (continuous_id.prodMk continuous_const))
  have himage := intermediate_value_Icc ha hcont.continuousOn
  have hmem : φ ∈ Icc ((fun b : ℝ => θ + increment b θ) 0) (θ + increment a θ) := by
    simpa using hφ
  obtain ⟨b, _, rfl⟩ := himage hmem
  intro hz
  apply hc
  rw [← cos_add_increment b θ, hz, mul_zero]

theorem shear_stays_below_half_pi {a θ : ℝ} (ha : 0 ≤ a)
    (hθ : θ ∈ Ico 0 (Real.pi / 2)) : θ + increment a θ < Real.pi / 2 := by
  by_contra! h
  have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
  exact shear_no_cos_zero_between ha hc ⟨hθ.2.le, h⟩ Real.cos_pi_div_two

end Pineda42339
