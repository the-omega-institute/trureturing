/- GID: D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.claim; result=D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.result; claim=D5/S3/Quantum/Dynamics/CafaroSchneelochTriangleRefutation.claim
   digest: One smooth qubit trajectory gives a reverse triangle inequality for volume complexity. -/

import D5.S3.Quantum.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Interval Real Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open D5.S3.Quantum.FiniteDimensional (QubitMatrix)

namespace D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation

noncomputable section

private def smoothstep (u : ℝ) : ℝ := 3 * u ^ 2 - 2 * u ^ 3

/-- Extend the smoothstep from [0,1] by its constant endpoint values. -/
private def step (u : ℝ) : ℝ := smoothstep (max 0 (min 1 u))

private theorem step_of_nonpos {u : ℝ} (h : u ≤ 0) : step u = 0 := by
  rw [step, max_eq_left ((min_le_right _ _).trans h)]
  norm_num [smoothstep]

private theorem step_of_mem {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) : step u = smoothstep u := by
  rw [step, min_eq_right h₁, max_eq_right h₀]

private theorem step_of_one_le {u : ℝ} (h : 1 ≤ u) : step u = 1 := by
  rw [step, min_eq_left h, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [smoothstep]

private def q (t : ℝ) : ℝ := step (4 * t) - step (4 * (t - 1)) / 2

private theorem q_first_ramp {t : ℝ} (ht : t ∈ Icc 0 (1 / 4)) : q t = smoothstep (4 * t) := by
  rw [q, step_of_mem (by linarith [ht.1]) (by linarith [ht.2]),
    step_of_nonpos (by linarith [ht.2])]
  ring

private theorem q_first_flat {t : ℝ} (ht : t ∈ Icc (1 / 4) 1) : q t = 1 := by
  rw [q, step_of_one_le (by linarith [ht.1]), step_of_nonpos (by linarith [ht.2])]
  norm_num

private theorem q_second_ramp {t : ℝ} (ht : t ∈ Icc 1 (5 / 4)) :
    q t = 1 - smoothstep (4 * (t - 1)) / 2 := by
  rw [q, step_of_one_le (by linarith [ht.1]),
    step_of_mem (by linarith [ht.1]) (by linarith [ht.2])]

private theorem q_second_flat {t : ℝ} (ht : 5 / 4 ≤ t) : q t = 1 / 2 := by
  rw [q, step_of_one_le (by linarith), step_of_one_le (by linarith)]
  norm_num

private theorem q_zero : q 0 = 0 := by
  rw [q_first_ramp (by constructor <;> norm_num)]
  norm_num [smoothstep]

private theorem q_one : q 1 = 1 := q_first_flat ⟨by norm_num, le_rfl⟩

private theorem q_two : q 2 = 1 / 2 := q_second_flat (by norm_num)

private theorem q_continuous : Continuous q := by
  have hs : Continuous smoothstep := by unfold smoothstep; fun_prop
  have hstep : Continuous step := hs.comp (continuous_const.max (continuous_const.min continuous_id))
  unfold q
  fun_prop

/-- Integrate a quadratic in the smoothstep by the fundamental theorem of calculus. -/
private theorem integral_smoothstep_quadratic (a b c : ℝ) :
    (∫ u in (0 : ℝ)..1, a + b * smoothstep u + c * (smoothstep u) ^ 2) =
      a + b / 2 + c * (13 / 35) := by
  let F : ℝ → ℝ := fun u =>
    a * u + b * (u ^ 3 - u ^ 4 / 2) +
      c * (9 * u ^ 5 / 5 - 2 * u ^ 6 + 4 * u ^ 7 / 7)
  have hF (u : ℝ) :
      HasDerivAt F (a + b * smoothstep u + c * (smoothstep u) ^ 2) u := by
    have hp (n : ℕ) := (hasDerivAt_id u).fun_pow n
    convert ((hasDerivAt_id u).const_mul a).add
      (((hp 3).sub ((hp 4).div_const 2)).const_mul b) |>.add
      (((((hp 5).const_mul 9).div_const 5).sub ((hp 6).const_mul 2)).add
        (((hp 7).const_mul 4).div_const 7) |>.const_mul c) using 1
    · rfl
    · simp [smoothstep]
      ring
  have hi : Continuous (fun u : ℝ => a + b * smoothstep u + c * (smoothstep u) ^ 2) := by
    unfold smoothstep
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u) (hi.intervalIntegrable 0 1)]
  norm_num [F]
  ring

private theorem integral_between {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, f t = g t) :
    (∫ t in a..b, f t) = ∫ t in a..b, g t :=
  intervalIntegral.integral_congr (by rwa [uIcc_of_le hab])

private theorem integral_q_sq_first :
    (∫ t in (0 : ℝ)..1, q t ^ 2) = 59 / 70 := by
  have hq : Continuous (fun t => q t ^ 2) := q_continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable 0 (1 / 4)) (hq.intervalIntegrable (1 / 4) 1)]
  rw [integral_between (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (g := fun t => smoothstep (4 * t) ^ 2) (fun t ht => by rw [q_first_ramp ht])]
  rw [integral_between (by norm_num : (1 : ℝ) / 4 ≤ 1)
    (g := fun _ => 1) (fun t ht => by rw [q_first_flat ht, one_pow])]
  rw [intervalIntegral.integral_comp_mul_left (fun u => smoothstep u ^ 2) (by norm_num)]
  have hs := integral_smoothstep_quadratic 0 0 1
  norm_num at hs
  norm_num [hs]

private theorem integral_q_sq_second :
    (∫ t in (1 : ℝ)..2, q t ^ 2) = 47 / 140 := by
  have hq : Continuous (fun t => q t ^ 2) := q_continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable 1 (5 / 4)) (hq.intervalIntegrable (5 / 4) 2)]
  let f : ℝ → ℝ := fun u => 1 - smoothstep u + (1 / 4) * smoothstep u ^ 2
  rw [integral_between (by norm_num : (1 : ℝ) ≤ 5 / 4)
    (g := fun t => f ((t - 1) * 4)) (fun t ht => by
      rw [q_second_ramp ht, mul_comm 4]
      dsimp [f]
      ring)]
  rw [integral_between (by norm_num : (5 : ℝ) / 4 ≤ 2)
    (g := fun _ => 1 / 4) (fun t ht => by rw [q_second_flat ht.1]; norm_num)]
  rw [intervalIntegral.integral_comp_sub_right (fun t => f (t * 4)) 1,
    intervalIntegral.integral_comp_mul_right f (by norm_num)]
  have hs : (∫ u in (0 : ℝ)..1, f u) = 83 / 140 := by
    convert integral_smoothstep_quadratic 1 (-1) (1 / 4) using 1
    · apply intervalIntegral.integral_congr
      intro u _
      dsimp [f]
      ring
    · norm_num
  norm_num [hs]

private theorem integral_displacement_sq_second :
    (∫ t in (1 : ℝ)..2, (q t - 1) ^ 2) = 59 / 280 := by
  have hq : Continuous (fun t => (q t - 1) ^ 2) := (q_continuous.sub continuous_const).pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable 1 (5 / 4)) (hq.intervalIntegrable (5 / 4) 2)]
  let f : ℝ → ℝ := fun u => (1 / 4) * smoothstep u ^ 2
  rw [integral_between (by norm_num : (1 : ℝ) ≤ 5 / 4)
    (g := fun t => f ((t - 1) * 4)) (fun t ht => by
      rw [q_second_ramp ht, mul_comm 4]
      dsimp [f]
      ring)]
  rw [integral_between (by norm_num : (5 : ℝ) / 4 ≤ 2)
    (g := fun _ => 1 / 4) (fun t ht => by rw [q_second_flat ht.1]; norm_num)]
  rw [intervalIntegral.integral_comp_sub_right (fun t => f (t * 4)) 1,
    intervalIntegral.integral_comp_mul_right f (by norm_num)]
  have hs : (∫ u in (0 : ℝ)..1, f u) = 13 / 140 := by
    convert integral_smoothstep_quadratic 0 0 (1 / 4) using 1 <;> norm_num [f]
  norm_num [hs]

private theorem integral_q_sq_full :
    (∫ t in (0 : ℝ)..2, q t ^ 2) = 33 / 28 := by
  have hq : Continuous (fun t => q t ^ 2) := q_continuous.pow 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hq.intervalIntegrable 0 (1)) (hq.intervalIntegrable (1) 2),
    integral_q_sq_first, integral_q_sq_second]
  norm_num

private theorem smoothstep_bounds {u : ℝ} (hu : u ∈ Icc 0 1) :
    smoothstep u ∈ Icc 0 1 := by
  have h₀ : 0 ≤ u ^ 2 * (3 - 2 * u) := mul_nonneg (sq_nonneg _) (by linarith [hu.2])
  have h₁ : 0 ≤ (1 - u) ^ 2 * (1 + 2 * u) :=
    mul_nonneg (sq_nonneg _) (by linarith [hu.1])
  constructor <;> unfold smoothstep <;> nlinarith

private theorem step_bounds (u : ℝ) : step u ∈ Icc 0 1 := by
  apply smoothstep_bounds
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

private theorem q_bounds (t : ℝ) : q t ∈ Icc 0 1 := by
  by_cases ht : t ≤ 1
  · unfold q
    rw [step_of_nonpos (u := 4 * (t - 1)) (by linarith)]
    simpa using step_bounds (4 * t)
  · unfold q
    rw [step_of_one_le (by linarith)]
    obtain ⟨h₀, h₁⟩ := step_bounds (4 * (t - 1))
    exact ⟨by linarith, by linarith⟩

private theorem q_second_bounds {t : ℝ} (ht : 1 ≤ t) : q t ∈ Icc (1 / 2) 1 := by
  unfold q
  rw [step_of_one_le (by linarith)]
  obtain ⟨h₀, h₁⟩ := step_bounds (4 * (t - 1))
  exact ⟨by linarith, by linarith⟩

def theta (t : ℝ) : ℝ := Real.arccos (1 / 2 - q t)

def phi (t : ℝ) : ℝ := q t

private theorem cos_theta (t : ℝ) : Real.cos (theta t) = 1 / 2 - q t := by
  obtain ⟨h₀, h₁⟩ := q_bounds t
  exact Real.cos_arccos (by linarith) (by linarith)

private theorem theta_continuous : Continuous theta :=
  Real.continuous_arccos.comp (continuous_const.sub q_continuous)

private theorem theta_le_of_q_le {t u : ℝ} (h : q t ≤ q u) : theta t ≤ theta u :=
  Real.arccos_le_arccos (by linarith)

private theorem arccos_half : Real.arccos (1 / 2) = π / 3 := by
  rw [← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

private theorem arccos_neg_half : Real.arccos (-(1 / 2)) = 2 * π / 3 := by
  rw [Real.arccos_neg, arccos_half]
  ring

private theorem theta_bounds (t : ℝ) : theta t ∈ Icc (π / 3) (2 * π / 3) := by
  obtain ⟨h₀, h₁⟩ := q_bounds t
  rw [← arccos_half, ← arccos_neg_half]
  exact ⟨Real.arccos_le_arccos (by linarith), Real.arccos_le_arccos (by linarith)⟩

private theorem chart (t : ℝ) : theta t ∈ Ioo 0 π ∧ phi t ∈ Ico 0 (2 * π) := by
  obtain ⟨hθ₀, hθ₁⟩ := theta_bounds t
  obtain ⟨hφ₀, hφ₁⟩ := q_bounds t
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨hφ₀, by dsimp [phi]; linarith [Real.two_le_pi]⟩⟩

private theorem theta_zero : theta 0 = π / 3 := by
  simpa [theta, q_zero] using arccos_half

private theorem theta_one : theta 1 = 2 * π / 3 := by
  rw [theta, q_one, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, arccos_neg_half]

private theorem theta_two : theta 2 = π / 2 := by
  simp [theta, q_two]

private theorem image_Icc_of_bounds {f : ℝ → ℝ} (hf : Continuous f)
    {a b l h tmin tmax : ℝ} (hmin : tmin ∈ Icc a b) (hmax : tmax ∈ Icc a b)
    (hl : f tmin = l) (hh : f tmax = h) (hb : MapsTo f (Icc a b) (Icc l h)) :
    f '' Icc a b = Icc l h := by
  refine Subset.antisymm (image_subset_iff.mpr hb) ?_
  apply (isPreconnected_Icc.image f hf.continuousOn).Icc_subset
  · exact ⟨tmin, hmin, hl⟩
  · exact ⟨tmax, hmax, hh⟩

private theorem phi_image_first : phi '' Icc 0 1 = Icc 0 1 :=
  image_Icc_of_bounds q_continuous ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    q_zero q_one fun t _ => q_bounds t

private theorem phi_image_second : phi '' Icc 1 2 = Icc (1 / 2) 1 :=
  image_Icc_of_bounds q_continuous ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    q_two q_one fun _ ht => q_second_bounds ht.1

private theorem phi_image_full : phi '' Icc 0 2 = Icc 0 1 :=
  image_Icc_of_bounds q_continuous ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    q_zero q_one fun t _ => q_bounds t

private theorem theta_image_first : theta '' Icc 0 1 = Icc (π / 3) (2 * π / 3) :=
  image_Icc_of_bounds theta_continuous ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    theta_zero theta_one fun t _ => theta_bounds t

private theorem theta_image_second : theta '' Icc 1 2 = Icc (π / 2) (2 * π / 3) :=
  image_Icc_of_bounds theta_continuous ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    theta_two theta_one fun t ht => ⟨by
      rw [← theta_two]
      exact theta_le_of_q_le (by rw [q_two]; exact (q_second_bounds ht.1).1),
      (theta_bounds t).2⟩

private theorem theta_image_full : theta '' Icc 0 2 = Icc (π / 3) (2 * π / 3) :=
  image_Icc_of_bounds theta_continuous ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    theta_zero theta_one fun t _ => theta_bounds t

/-- The Fubini–Study area density in the paper's polar coordinates, Eq. (8). -/
def fsDensity (θ : ℝ) : ℝ := Real.sqrt (Real.sin θ ^ 2 / 16)

private theorem fsDensity_eq {θ : ℝ} (h : θ ∈ Icc 0 π) :
    fsDensity θ = Real.sin θ / 4 := by
  unfold fsDensity
  rw [show Real.sin θ ^ 2 / 16 = (Real.sin θ / 4) ^ 2 by ring,
    Real.sqrt_sq (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2) (by norm_num))]

/-- The integral of the density over an axis-aligned coordinate rectangle. -/
def rectangleArea (θlo θhi φlo φhi : ℝ) : ℝ :=
  ∫ θ in θlo..θhi, (∫ _φ in φlo..φhi, fsDensity θ)

private theorem rectangleArea_eq {θlo θhi : ℝ} (h₀ : 0 ≤ θlo) (h₁ : θlo ≤ θhi)
    (h₂ : θhi ≤ π) (φlo φhi : ℝ) :
    rectangleArea θlo θhi φlo φhi =
      (Real.cos θlo - Real.cos θhi) * (φhi - φlo) / 4 := by
  unfold rectangleArea
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  have h : (∫ θ in θlo..θhi, fsDensity θ) = ∫ θ in θlo..θhi, Real.sin θ / 4 := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le h₁] at hθ
    exact fsDensity_eq ⟨h₀.trans hθ.1, hθ.2.trans h₂⟩
  rw [h, intervalIntegral.integral_div, integral_sin]
  ring

def instantaneousArea (θ φ : ℝ → ℝ) (a t : ℝ) : ℝ :=
  rectangleArea (min (θ a) (θ t)) (max (θ a) (θ t)) (min (φ a) (φ t)) (max (φ a) (φ t))

def coordinateRange (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := f '' Icc a b

def maximumArea (θ φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  rectangleArea (sInf (coordinateRange θ a b)) (sSup (coordinateRange θ a b))
    (sInf (coordinateRange φ a b)) (sSup (coordinateRange φ a b))

def meanArea (θ φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, instantaneousArea θ φ a t) / (b - a)

def volumeComplexity (θ φ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (maximumArea θ φ a b - meanArea θ φ a b) / maximumArea θ φ a b

private abbrev instantaneous := instantaneousArea theta phi
private abbrev maximalVolume := maximumArea theta phi
private abbrev averageVolume := meanArea theta phi
private abbrev complexity := volumeComplexity theta phi

private theorem instantaneous_eq (a t : ℝ) : instantaneous a t = (q t - q a) ^ 2 / 4 := by
  have ha := (chart a).1
  have ht := (chart t).1
  rcases le_total (q a) (q t) with h | h
  · have hθ := theta_le_of_q_le h
    unfold instantaneous instantaneousArea phi
    rw [min_eq_left hθ, max_eq_right hθ, min_eq_left h, max_eq_right h,
      rectangleArea_eq ha.1.le hθ ht.2.le, cos_theta, cos_theta]
    ring
  · have hθ := theta_le_of_q_le h
    unfold instantaneous instantaneousArea phi
    rw [min_eq_right hθ, max_eq_left hθ, min_eq_right h, max_eq_left h,
      rectangleArea_eq ht.1.le hθ ha.2.le, cos_theta, cos_theta]
    ring

private theorem maximalVolume_of_ranges {a b θlo θhi φlo φhi : ℝ}
    (hθ : theta '' Icc a b = Icc θlo θhi) (hφ : phi '' Icc a b = Icc φlo φhi)
    (hθ₀ : 0 ≤ θlo) (hθ₁ : θlo ≤ θhi) (hθ₂ : θhi ≤ π) (hφ₁ : φlo ≤ φhi) :
    maximalVolume a b = (Real.cos θlo - Real.cos θhi) * (φhi - φlo) / 4 := by
  unfold maximalVolume maximumArea coordinateRange
  rw [hθ, hφ, csInf_Icc hθ₁, csSup_Icc hθ₁, csInf_Icc hφ₁, csSup_Icc hφ₁,
    rectangleArea_eq hθ₀ hθ₁ hθ₂]

private theorem maximalVolume_first : maximalVolume 0 1 = 1 / 4 := by
  rw [maximalVolume_of_ranges theta_image_first phi_image_first
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by norm_num),
    ← theta_zero, ← theta_one, cos_theta, cos_theta, q_zero, q_one]
  norm_num

private theorem maximalVolume_second : maximalVolume 1 2 = 1 / 16 := by
  rw [maximalVolume_of_ranges theta_image_second phi_image_second
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by norm_num),
    ← theta_two, ← theta_one, cos_theta, cos_theta, q_two, q_one]
  norm_num

private theorem maximalVolume_full : maximalVolume 0 2 = 1 / 4 := by
  rw [maximalVolume_of_ranges theta_image_full phi_image_full
    (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by norm_num),
    ← theta_zero, ← theta_one, cos_theta, cos_theta, q_zero, q_one]
  norm_num

private theorem averageVolume_first : averageVolume 0 1 = 59 / 280 := by
  simp_rw [averageVolume, meanArea, instantaneous_eq, q_zero, sub_zero]
  rw [intervalIntegral.integral_div, integral_q_sq_first]
  norm_num

private theorem averageVolume_second : averageVolume 1 2 = 59 / 1120 := by
  simp_rw [averageVolume, meanArea, instantaneous_eq, q_one]
  rw [intervalIntegral.integral_div, integral_displacement_sq_second]
  norm_num

private theorem averageVolume_full : averageVolume 0 2 = 33 / 224 := by
  simp_rw [averageVolume, meanArea, instantaneous_eq, q_zero, sub_zero]
  rw [intervalIntegral.integral_div, integral_q_sq_full]
  norm_num

private theorem complexity_first : complexity 0 1 = 11 / 70 := by
  norm_num [complexity, volumeComplexity, maximalVolume_first, averageVolume_first]

private theorem complexity_second : complexity 1 2 = 11 / 70 := by
  norm_num [complexity, volumeComplexity, maximalVolume_second, averageVolume_second]

private theorem complexity_full : complexity 0 2 = 23 / 56 := by
  norm_num [complexity, volumeComplexity, maximalVolume_full, averageVolume_full]

private def stepSlope (u : ℝ) : ℝ :=
  let v := max 0 (min 1 u)
  6 * v * (1 - v)

private theorem smoothstep_hasDerivAt (u : ℝ) :
    HasDerivAt smoothstep (6 * u * (1 - u)) u := by
  have hp (n : ℕ) := (hasDerivAt_id u).fun_pow n
  convert ((hp 2).const_mul 3).sub ((hp 3).const_mul 2) using 1
  · rfl
  · simp
    ring

private theorem hasDerivAt_step_zero : HasDerivAt step 0 0 := by
  have hL : HasDerivWithinAt step 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem
      (fun _ ht => step_of_nonpos ht) (by simp)
  have hz : HasDerivAt smoothstep 0 0 := by simpa using smoothstep_hasDerivAt 0
  have hR : HasDerivWithinAt step 0 (Icc 0 1) 0 :=
    hz.hasDerivWithinAt.congr_of_mem (fun _ ht => step_of_mem ht.1 ht.2) ⟨le_rfl, zero_le_one⟩
  have h := hL.union hR
  rw [Iic_union_Icc_eq_Iic zero_le_one] at h
  exact h.hasDerivAt (Iic_mem_nhds zero_lt_one)

private theorem hasDerivAt_step_one : HasDerivAt step 0 1 := by
  have ho : HasDerivAt smoothstep 0 1 := by simpa using smoothstep_hasDerivAt 1
  have hL : HasDerivWithinAt step 0 (Icc 0 1) 1 :=
    ho.hasDerivWithinAt.congr_of_mem (fun _ ht => step_of_mem ht.1 ht.2) ⟨zero_le_one, le_rfl⟩
  have hR : HasDerivWithinAt step 0 (Ici 1) 1 :=
    (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_mem
      (fun _ ht => step_of_one_le ht) (by simp)
  have h := hL.union hR
  rw [Icc_union_Ici_eq_Ici zero_le_one] at h
  exact h.hasDerivAt (Ici_mem_nhds zero_lt_one)

private theorem hasDerivAt_step (u : ℝ) : HasDerivAt step (stepSlope u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h : step =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      exact step_of_nonpos ht.le
    simpa [stepSlope, max_eq_left ((min_le_right 1 u).trans hu.le)] using
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq h
  · simpa [stepSlope] using hasDerivAt_step_zero
  rcases lt_trichotomy u 1 with hu' | rfl | hu'
  · have h : step =ᶠ[𝓝 u] smoothstep := by
      filter_upwards [Ioo_mem_nhds hu hu'] with t ht
      exact step_of_mem ht.1.le ht.2.le
    simpa [stepSlope, min_eq_right hu'.le, max_eq_right hu.le] using
      (smoothstep_hasDerivAt u).congr_of_eventuallyEq h
  · simpa [stepSlope] using hasDerivAt_step_one
  · have h : step =ᶠ[𝓝 u] (fun _ => 1) := by
      filter_upwards [Ioi_mem_nhds hu'] with t ht
      exact step_of_one_le ht.le
    simpa [stepSlope, min_eq_left hu'.le, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using
      (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq h

private theorem q_contDiff : ContDiff ℝ 1 q := by
  have hs : ContDiff ℝ 1 step := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun u => (hasDerivAt_step u).differentiableAt, ?_⟩
    have h : deriv step = stepSlope := funext fun u => (hasDerivAt_step u).deriv
    rw [h]
    have hclip : Continuous (fun u : ℝ => max 0 (min 1 u)) :=
      continuous_const.max (continuous_const.min continuous_id)
    unfold stepSlope
    fun_prop
  have h₁ : ContDiff ℝ 1 (fun t : ℝ => 4 * t) := by fun_prop
  have h₂ : ContDiff ℝ 1 (fun t : ℝ => 4 * (t - 1)) := by fun_prop
  exact (hs.comp h₁).sub ((hs.comp h₂).div_const 2)

private theorem theta_contDiff : ContDiff ℝ 1 theta := by
  have h : ContDiff ℝ 1 (fun t => 1 / 2 - q t) := contDiff_const.sub q_contDiff
  apply contDiff_iff_contDiffAt.mpr
  intro t
  obtain ⟨h₀, h₁⟩ := q_bounds t
  exact (Real.contDiffAt_arccos (by linarith) (by linarith)).comp t h.contDiffAt

private def c (t : ℝ) : ℂ := Real.cos (theta t / 2)
private def s (t : ℝ) : ℂ := Real.sin (theta t / 2)
private def phase (t : ℝ) : ℂ := Complex.exp ((phi t : ℂ) * Complex.I)

/-- A unitary frame with the paper's Bloch representative as its first column. -/
def U (t : ℝ) : QubitMatrix :=
  !![c t, -s t; phase t * s t, phase t * c t]

def ψ (t : ℝ) : Fin 2 → ℂ := fun i => U t i 0

/-- The state is exactly the standard Bloch representative in Eq. (3). -/
private theorem state_in_chart (t : ℝ) :
    ψ t = ![(Real.cos (theta t / 2) : ℂ),
      Complex.exp ((phi t : ℂ) * Complex.I) * (Real.sin (theta t / 2) : ℂ)] := by
  funext i
  fin_cases i <;> simp [ψ, U, c, s, phase]

private theorem c_sq_add_s_sq (t : ℝ) : c t ^ 2 + s t ^ 2 = 1 := by
  unfold c s
  exact_mod_cast Real.cos_sq_add_sin_sq (theta t / 2)

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (phi t)

private theorem phase_mul_conj (t : ℝ) : phase t * conj (phase t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]
  simp

private theorem conj_c (t : ℝ) : conj (c t) = c t := Complex.conj_ofReal _
private theorem conj_s (t : ℝ) : conj (s t) = s t := Complex.conj_ofReal _

private theorem U_mul_star (t : ℝ) : U t * (U t)ᴴ = 1 := by
  have hsum := c_sq_add_s_sq t
  have hphase := phase_mul_conj t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, conj_c, conj_s]
  · linear_combination hsum
  · ring
  · ring
  · linear_combination (phase t * conj (phase t)) * hsum + hphase

private theorem U_star_mul (t : ℝ) : (U t)ᴴ * U t = 1 := by
  exact mul_eq_one_comm.mp (U_mul_star t)

private theorem state_normalized (t : ℝ) : ∑ i : Fin 2, ‖ψ t i‖ ^ 2 = 1 := by
  simp only [Fin.sum_univ_two, ψ, U, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, norm_mul, phase_norm, one_mul]
  unfold c s
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq (theta t / 2)

private theorem sin_half_pos (t : ℝ) : 0 < Real.sin (theta t / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [(chart t).1.1])
    (by linarith [(chart t).1.2, Real.pi_pos])

private theorem half_angle_bounds (t : ℝ) : theta t / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [(chart t).1.1, Real.pi_pos], by linarith [(chart t).1.2]⟩

private theorem state_amplitudes (t : ℝ) : ψ t 0 = c t ∧ ψ t 1 = phase t * s t := by
  constructor <;> simp [ψ, U]

/-- Recover both angles using the amplitudes and principal arguments in Eq. (3). -/
private theorem recover_angles (t : ℝ) :
    2 * Real.arctan (‖ψ t 1‖ / ‖ψ t 0‖) = theta t ∧
      (ψ t 1).arg - (ψ t 0).arg = phi t := by
  obtain ⟨h₀, h₁⟩ := state_amplitudes t
  have hcos := Real.cos_pos_of_mem_Ioo (half_angle_bounds t)
  have hsin := sin_half_pos t
  have hφ : phi t ∈ Set.Ioc (-π) π := by
    obtain ⟨hl, hu⟩ := q_bounds t
    change -π < q t ∧ q t ≤ π
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.two_le_pi]⟩
  rw [h₀, h₁]
  constructor
  · rw [norm_mul, phase_norm, one_mul]
    unfold c s
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hcos.le,
      Real.norm_of_nonneg hsin.le, ← Real.tan_eq_sin_div_cos,
      Real.arctan_tan (half_angle_bounds t).1 (half_angle_bounds t).2]
    ring
  · unfold c s phase
    rw [Complex.arg_mul_real hsin, Complex.arg_ofReal_of_nonneg hcos.le, sub_zero,
      Complex.arg_exp_mul_I]
    apply (toIocMod_eq_self Real.two_pi_pos).2
    rwa [show -π + 2 * π = π by ring]

private theorem state_first_probability (t : ℝ) : ‖ψ t 0‖ ^ 2 = 3 / 4 - q t / 2 := by
  rw [(state_amplitudes t).1]
  unfold c
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h := Real.cos_two_mul (theta t / 2)
  rw [show 2 * (theta t / 2) = theta t by ring, cos_theta] at h
  linarith

/-- Distinct first-component probabilities rule out equality up to global phase. -/
private theorem endpoint_rays_distinct :
    (∀ z : ℂ, ‖z‖ = 1 → ψ 0 ≠ z • ψ 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ψ 1 ≠ z • ψ 2) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ψ 0 ≠ z • ψ 2) := by
  have h {a b : ℝ} (hq : q a ≠ q b) (z : ℂ) (hz : ‖z‖ = 1) : ψ a ≠ z • ψ b := by
    intro he
    have he₀ : ψ a 0 = z * ψ b 0 := congrFun he 0
    have hs : ‖ψ a 0‖ ^ 2 = ‖ψ b 0‖ ^ 2 := by rw [he₀, norm_mul, hz, one_mul]
    rw [state_first_probability, state_first_probability] at hs
    exact hq (by linarith)
  exact ⟨h (by norm_num [q_zero, q_one]), h (by norm_num [q_one, q_two]),
    h (by norm_num [q_zero, q_two])⟩

private theorem c_contDiff : ContDiff ℝ 1 c := by
  have h : ContDiff ℝ 1 (fun t => Real.cos (theta t / 2)) :=
    (theta_contDiff.div_const 2).cos
  exact Complex.ofRealCLM.contDiff.comp h

private theorem s_contDiff : ContDiff ℝ 1 s := by
  have h : ContDiff ℝ 1 (fun t => Real.sin (theta t / 2)) :=
    (theta_contDiff.div_const 2).sin
  exact Complex.ofRealCLM.contDiff.comp h

private theorem phase_contDiff : ContDiff ℝ 1 phase := by
  have h : ContDiff ℝ 1 phi := q_contDiff
  have hc : ContDiff ℝ 1 (fun t => (Real.cos (phi t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h.cos
  have hs : ContDiff ℝ 1 (fun t => (Real.sin (phi t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h.sin
  have heq : phase = fun t => (Real.cos (phi t) : ℂ) + (Real.sin (phi t) : ℂ) * Complex.I := by
    funext t
    rw [phase, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [heq]
  exact hc.add (hs.mul contDiff_const)

private theorem U_contDiff : ContDiff ℝ 1 U := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact c_contDiff
  · exact s_contDiff.neg
  · exact phase_contDiff.mul s_contDiff
  · exact phase_contDiff.mul c_contDiff

private theorem hasDerivAt_entries {F : ℝ → QubitMatrix} {F' : QubitMatrix} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j : Fin 2, HasDerivAt (fun x => F x i j) (F' i j) t := by
  change HasDerivAt (fun x (i j : Fin 2) => F x i j) (fun i j => F' i j) t ↔ _
  exact hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)

private theorem hasDerivAt_conjTranspose {F : ℝ → QubitMatrix} {F' : QubitMatrix}
    {t : ℝ} (h : HasDerivAt F F' t) :
    HasDerivAt (fun x => (F x)ᴴ) F'ᴴ t := by
  apply hasDerivAt_entries.mpr
  intro i j
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_entries.mp h j i)

private theorem hasDerivAt_matrix_mul {F G : ℝ → QubitMatrix} {F' G' : QubitMatrix} {t : ℝ}
    (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun x => F x * G x) (F' * G t + F t * G') t := by
  apply hasDerivAt_entries.mpr
  intro i j
  have h (k : Fin 2) := (hasDerivAt_entries.mp hF i k).mul (hasDerivAt_entries.mp hG k j)
  convert (h 0).add (h 1) using 1
  · funext x
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The Hamiltonian for the whole trajectory, in units with ℏ = 1. -/
def H (t : ℝ) : QubitMatrix := Complex.I • (deriv U t * (U t)ᴴ)

private theorem H_continuous : Continuous H := by
  unfold H
  exact (continuous_const (y := Complex.I)).smul
    ((U_contDiff.continuous_deriv le_rfl).matrix_mul U_contDiff.continuous.matrix_conjTranspose)

private theorem H_hermitian (t : ℝ) : (H t).IsHermitian := by
  have hU := (U_contDiff.differentiable_one t).hasDerivAt
  have hprod := hasDerivAt_matrix_mul hU (hasDerivAt_conjTranspose hU)
  have hconst : (fun x => U x * (U x)ᴴ) = (fun _ : ℝ => (1 : QubitMatrix)) :=
    funext U_mul_star
  rw [hconst] at hprod
  have hsum : deriv U t * (U t)ᴴ + U t * (deriv U t)ᴴ = 0 := by
    exact hprod.unique (hasDerivAt_const t (1 : QubitMatrix))
  have hskew : U t * (deriv U t)ᴴ = -(deriv U t * (U t)ᴴ) :=
    eq_neg_of_add_eq_zero_right hsum
  change (H t)ᴴ = H t
  rw [H, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hskew, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

private theorem state_hasDerivAt (t : ℝ) : HasDerivAt ψ (fun i => deriv U t i 0) t := by
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_entries.mp
    (U_contDiff.differentiable_one t).hasDerivAt i 0

private theorem schrodinger (t : ℝ) : Complex.I • deriv ψ t = (H t).mulVec (ψ t) := by
  have hU : H t * U t = Complex.I • deriv U t := by
    rw [H, Matrix.smul_mul, mul_assoc, U_star_mul, mul_one]
  rw [(state_hasDerivAt t).deriv]
  funext i
  exact (congrFun (congrFun hU i) (0 : Fin 2)).symm

/-- Both coordinates vary on the closed segment. -/
def VariesOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, f x ≠ f y

def SegmentAdmissible (θ φ : ℝ → ℝ) (a b : ℝ) : Prop :=
  VariesOn θ a b ∧ VariesOn φ a b ∧ 0 < maximumArea θ φ a b

/-- For normalized states, a unit scalar is precisely the freedom of the ray. -/
def DistinctRays (v w : Fin 2 → ℂ) : Prop := ∀ z : ℂ, ‖z‖ = 1 → v ≠ z • w

def ChartEvolution (state : ℝ → Fin 2 → ℂ) (ham : ℝ → QubitMatrix)
    (θ φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 state ∧ Continuous ham ∧ ∀ t : ℝ,
    (ham t).IsHermitian ∧ HasDerivAt state (deriv state t) t ∧
    Complex.I • deriv state t = (ham t).mulVec (state t) ∧
    (∑ i : Fin 2, ‖state t i‖ ^ 2) = 1 ∧
    2 * Real.arctan (‖state t 1‖ / ‖state t 0‖) = θ t ∧
    (state t 1).arg - (state t 0).arg = φ t ∧
    θ t ∈ Ioo 0 π ∧ φ t ∈ Ico 0 (2 * π)

/-- The universal triangle inequality even within the regular two-coordinate chart. -/
def claim : Prop :=
  ∀ (state : ℝ → Fin 2 → ℂ) (ham : ℝ → QubitMatrix) (θ φ : ℝ → ℝ),
    ChartEvolution state ham θ φ → ∀ a b c : ℝ, a < b → b < c →
    DistinctRays (state a) (state b) → DistinctRays (state b) (state c) →
    DistinctRays (state a) (state c) →
    SegmentAdmissible θ φ a b → SegmentAdmissible θ φ b c → SegmentAdmissible θ φ a c →
    volumeComplexity θ φ a c ≤ volumeComplexity θ φ a b + volumeComplexity θ φ b c

/-- Segment indices 0, 1 and 2 denote [0,1], [1,2] and [0,2], respectively. -/
def segmentFigures (i : Fin 3) : ℝ × ℝ × ℝ :=
  let a : ℝ := if i = 1 then 1 else 0
  let b : ℝ := if i = 0 then 1 else 2
  (averageVolume a b, maximalVolume a b, complexity a b)

def expectedFigures (i : Fin 3) : ℝ × ℝ × ℝ :=
  if i = 0 then (59 / 280, 1 / 4, 11 / 70)
  else if i = 1 then (59 / 1120, 1 / 16, 11 / 70)
  else (33 / 224, 1 / 4, 23 / 56)

/-- The average, normalizer and complexity, evaluated from the defining integrals. -/
theorem exactFigures (i : Fin 3) : segmentFigures i = expectedFigures i := by
  fin_cases i
  · change (averageVolume 0 1, maximalVolume 0 1, complexity 0 1) = _
    rw [averageVolume_first, maximalVolume_first, complexity_first]
    rfl
  · change (averageVolume 1 2, maximalVolume 1 2, complexity 1 2) = _
    rw [averageVolume_second, maximalVolume_second, complexity_second]
    rfl
  · change (averageVolume 0 2, maximalVolume 0 2, complexity 0 2) = _
    rw [averageVolume_full, maximalVolume_full, complexity_full]
    rfl

private theorem varies_of_image {f : ℝ → ℝ} {a b l r : ℝ}
    (h : f '' Icc a b = Icc l r) (hlt : l < r) : VariesOn f a b := by
  obtain ⟨x, hx, hxl⟩ := show l ∈ f '' Icc a b by rw [h]; exact ⟨le_rfl, hlt.le⟩
  obtain ⟨y, hy, hyr⟩ := show r ∈ f '' Icc a b by rw [h]; exact ⟨hlt.le, le_rfl⟩
  exact ⟨x, hx, y, hy, by rw [hxl, hyr]; exact hlt.ne⟩

/-- The fixed witness, including physical admissibility, range endpoints, and exact gap. -/
theorem counterexample :
    ContDiff ℝ 1 U ∧ (∀ t, U t * (U t)ᴴ = 1 ∧ (U t)ᴴ * U t = 1) ∧
    ChartEvolution ψ H theta phi ∧
    (∀ t, ψ t = ![(Real.cos (theta t / 2) : ℂ),
      Complex.exp ((phi t : ℂ) * Complex.I) * (Real.sin (theta t / 2) : ℂ)]) ∧
    (DistinctRays (ψ 0) (ψ 1) ∧ DistinctRays (ψ 1) (ψ 2) ∧ DistinctRays (ψ 0) (ψ 2)) ∧
    (SegmentAdmissible theta phi 0 1 ∧ SegmentAdmissible theta phi 1 2 ∧
      SegmentAdmissible theta phi 0 2) ∧
    (theta '' Icc 0 1 = Icc (π / 3) (2 * π / 3) ∧ theta '' Icc 1 2 = Icc (π / 2) (2 * π / 3) ∧
      theta '' Icc 0 2 = Icc (π / 3) (2 * π / 3) ∧
      phi '' Icc 0 1 = Icc 0 1 ∧ phi '' Icc 1 2 = Icc (1 / 2) 1 ∧ phi '' Icc 0 2 = Icc 0 1) ∧
    volumeComplexity theta phi 0 1 = 11 / 70 ∧ volumeComplexity theta phi 1 2 = 11 / 70 ∧
    volumeComplexity theta phi 0 2 = 23 / 56 ∧
    volumeComplexity theta phi 0 2 -
      (volumeComplexity theta phi 0 1 + volumeComplexity theta phi 1 2) = 27 / 280 ∧
    ¬ (volumeComplexity theta phi 0 2 ≤
      volumeComplexity theta phi 0 1 + volumeComplexity theta phi 1 2) := by
  have h₀ : (averageVolume 0 1, maximalVolume 0 1, complexity 0 1) =
      ((59 : ℝ) / 280, (1 : ℝ) / 4, (11 : ℝ) / 70) := exactFigures 0
  have h₁ : (averageVolume 1 2, maximalVolume 1 2, complexity 1 2) =
      ((59 : ℝ) / 1120, (1 : ℝ) / 16, (11 : ℝ) / 70) := exactFigures 1
  have h₂ : (averageVolume 0 2, maximalVolume 0 2, complexity 0 2) =
      ((33 : ℝ) / 224, (1 : ℝ) / 4, (23 : ℝ) / 56) := exactFigures 2
  have c₀ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h₀
  have c₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h₁
  have c₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h₂
  change complexity 0 1 = 11 / 70 at c₀
  change complexity 1 2 = 11 / 70 at c₁
  change complexity 0 2 = 23 / 56 at c₂
  refine ⟨U_contDiff, fun t => ⟨U_mul_star t, U_star_mul t⟩, ?_, state_in_chart, endpoint_rays_distinct,
    ⟨?_, ?_, ?_⟩, ⟨theta_image_first, theta_image_second, theta_image_full,
      phi_image_first, phi_image_second, phi_image_full⟩, c₀, c₁, c₂, ?_, ?_⟩
  · refine ⟨contDiff_pi.mpr fun i => (?_ : ContDiff ℝ 1 fun t => U t i 0), H_continuous, ?_⟩
    · exact (contDiff_pi.mp (contDiff_pi.mp U_contDiff i)) 0
    · intro t
      have h := state_hasDerivAt t
      exact ⟨H_hermitian t, h.deriv ▸ h, schrodinger t, state_normalized t,
        (recover_angles t).1, (recover_angles t).2, (chart t).1, (chart t).2⟩
  · refine ⟨varies_of_image theta_image_first (by linarith [Real.pi_pos]),
      varies_of_image phi_image_first (by norm_num), ?_⟩
    change 0 < maximalVolume 0 1
    norm_num [maximalVolume_first]
  · refine ⟨varies_of_image theta_image_second (by linarith [Real.pi_pos]),
      varies_of_image phi_image_second (by norm_num), ?_⟩
    change 0 < maximalVolume 1 2
    norm_num [maximalVolume_second]
  · refine ⟨varies_of_image theta_image_full (by linarith [Real.pi_pos]),
      varies_of_image phi_image_full (by norm_num), ?_⟩
    change 0 < maximalVolume 0 2
    norm_num [maximalVolume_full]
  · change complexity 0 2 - (complexity 0 1 + complexity 1 2) = _
    norm_num [c₀, c₁, c₂]
  · change ¬ (complexity 0 2 ≤ complexity 0 1 + complexity 1 2)
    norm_num [c₀, c₁, c₂]

theorem result : ¬ claim := by
  intro universal
  obtain ⟨_, _, he, _, ⟨hab, hbc, hac⟩, ⟨hsab, hsbc, hsac⟩, _, _, _, _, _, hreverse⟩ :=
    counterexample
  exact hreverse (universal ψ H theta phi he 0 1 2 (by norm_num) (by norm_num)
    hab hbc hac hsab hsbc hsac)

end

end D5.S3.Quantum.Dynamics.CafaroSchneelochTriangleRefutation
