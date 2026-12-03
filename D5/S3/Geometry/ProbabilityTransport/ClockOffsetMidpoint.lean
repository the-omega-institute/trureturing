/- GID: D5/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ClockOffsetMidpoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first paired clock history can have only offset-specific signed certificates. -/

module
public import D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
import all D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
public import D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The endpoint mean lies beyond the hyperbolic response of any single shared offset. -/

set_option autoImplicit false

public section

open Finset Real
open D5.S3.Geometry.ProbabilityTransport.ClockOffsetSeparation
open D5.S3.Geometry.ProbabilityTransport.FiniteRateDelayStability
open D5.S3.Geometry.ProbabilityTransport.WindowAdaptiveBudget

namespace D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint

noncomputable section

private def hyperbolaForm (d x y : ℝ) : ℝ :=
  (y - cosh d * x)^2 - sinh d^2 * x^2

private theorem hyperbola_form_sinh (d t c : ℝ) :
    hyperbolaForm d (c * sinh t) (c * sinh (t + d)) = c^2 * sinh d^2 := by
  unfold hyperbolaForm
  rw [Real.sinh_add]
  calc
    _ = c^2 * sinh d^2 * (cosh t^2 - sinh t^2) := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, mul_one]

private theorem midpoint_sinh (d t : ℝ) :
    (sinh (t - d) + sinh (t + d)) / 2 = cosh d * sinh t := by
  rw [Real.sinh_sub, Real.sinh_add]
  ring

/-- Response columns of the first cell’s paired commands, indexed by preparation cell. -/
@[expose] def firstColumns {n : ℕ} (rate : Fin (n + 1) → ℝ) (b u : ℝ)
    (j : Fin (n + 1)) (k : Fin 2) : ℝ :=
  coeff rate (pairedCommand rate b (0, k)) u j

/-- The mean of the first cell’s unit-mass responses at the two extreme offsets. -/
@[expose] def endpointMidpoint {n : ℕ} (rate : Fin (n + 1) → ℝ) (b : ℝ) (k : Fin 2) : ℝ :=
  (firstColumns rate b (-b) 0 k + firstColumns rate b b 0 k) / 2

private theorem first_column {n : ℕ} (rate : Fin (n + 1) → ℝ) (b u : ℝ)
    (hb : 0 < b) (hu : |u| ≤ b) (hr : 0 < rate 0) (k : Fin 2) :
    firstColumns rate b u 0 k = (log 2 / sqrt 2) *
      sinh (rate 0 * (2 * b + u) + (k.val : ℝ) * (rate 0 * b)) := by
  have harg : (pairedCommand rate b (0, k) + u) * rate 0 - log 2 =
      rate 0 * (2 * b + u) + (k.val : ℝ) * (rate 0 * b) := by
    simp [pairedCommand, activation]
    field_simp
    ring
  unfold firstColumns coeff
  rw [harg, max_eq_right]
  have h₁ := (abs_le.mp hu).1
  have h₂ : 0 ≤ (k.val : ℝ) := by positivity
  exact add_nonneg (mul_nonneg hr.le (by linarith)) (mul_nonneg h₂ (mul_nonneg hr.le hb.le))

private theorem another_column {n : ℕ} (rate : Fin (n + 1) → ℝ) (b u : ℝ)
    (hb : 0 < b) (hu : |u| ≤ b) (j : Fin (n + 1)) (k : Fin 2)
    (hr : 0 < rate j) (hgap : 4 * b ≤ activation rate j - activation rate 0) :
    firstColumns rate b u j k = 0 := by
  have ht := (command_bounds (rate := rate) hb hu (0, k)).2
  have hle : pairedCommand rate b (0, k) + u ≤ activation rate j := by
    change pairedCommand rate b (0, k) + u ≤ activation rate 0 + 4 * b at ht
    linarith
  have ha := (le_div_iff₀ hr).mp hle
  simp [firstColumns, coeff, max_eq_left (sub_nonpos.mpr ha)]

/-- Every single shared offset has a strict signed certificate for the endpoint midpoint.
Every fixed weight vector fails the strict certificate at one of the endpoints. -/
theorem endpoint_midpoint_pointwise_only {n : ℕ} (rate : Fin (n + 1) → ℝ)
    (b : ℝ) (hb : 0 < b) (hr0 : 0 < rate 0)
    (hgap : ∀ j ≠ 0, 4 * b ≤ activation rate j - activation rate 0) :
    (∀ u, |u| ≤ b → ¬ Fits (firstColumns rate b u) (endpointMidpoint rate b) 0 ∧
      ∃ w, Separates (firstColumns rate b u) (endpointMidpoint rate b) w 0) ∧
    (∀ w, ¬ Separates (firstColumns rate b (-b)) (endpointMidpoint rate b) w 0 ∨
      ¬ Separates (firstColumns rate b b) (endpointMidpoint rate b) w 0) := by
  let g := log 2 / sqrt 2
  let d := rate 0 * b
  let t (u : ℝ) := rate 0 * (2 * b + u)
  let r := endpointMidpoint rate b
  have hpos (j : Fin (n + 1)) (hj : j ≠ 0) : 0 < rate j := by
    have h0 : 0 < activation rate 0 := div_pos log_positive hr0
    have hact : 0 < activation rate j := by linarith [hgap j hj]
    by_contra! hnonpos
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos log_positive.le hnonpos)) hact
  have hd : 0 < d := mul_pos hr0 hb
  have hs : 0 < sinh d := Real.sinh_pos_iff.mpr hd
  have hcosh : 1 < cosh d := Real.one_lt_cosh.mpr hd.ne'
  have hx (u : ℝ) (hu : |u| ≤ b) :
      firstColumns rate b u 0 0 = g * sinh (t u) := by
    simpa [g, t] using first_column rate b u hb hu hr0 0
  have hy (u : ℝ) (hu : |u| ≤ b) :
      firstColumns rate b u 0 1 = g * sinh (t u + d) := by
    simpa [g, t, d] using first_column rate b u hb hu hr0 1
  have hlo : |(-b)| ≤ b := by simp [abs_of_pos hb]
  have hhi : |b| ≤ b := by simp [abs_of_pos hb]
  have htl : t (-b) = t 0 - d := by dsimp [t, d]; ring
  have htr : t b = t 0 + d := by dsimp [t, d]; ring
  have hrx : r 0 = (g * cosh d) * sinh (t 0) := by
    change (firstColumns rate b (-b) 0 0 + firstColumns rate b b 0 0) / 2 = _
    rw [hx _ hlo, hx _ hhi, htl, htr]
    calc
      _ = g * ((sinh (t 0 - d) + sinh (t 0 + d))/2) := by ring
      _ = _ := by rw [midpoint_sinh]; ring
  have hry : r 1 = (g * cosh d) * sinh (t 0 + d) := by
    change (firstColumns rate b (-b) 0 1 + firstColumns rate b b 0 1) / 2 = _
    rw [hy _ hlo, hy _ hhi, htl, htr]
    rw [show t 0 - d + d = t 0 + d - d by ring]
    calc
      _ = g * ((sinh (t 0 + d - d) + sinh (t 0 + d + d))/2) := by ring
      _ = _ := by rw [midpoint_sinh]; ring
  constructor
  · intro u hu
    have hn : ¬ Fits (firstColumns rate b u) r 0 := by
      rintro ⟨p, hp, hsum, hfit⟩
      have hp1 : p 0 ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := p) (fun j _ => hp j) (mem_univ 0)
      have hsumOne (i : Fin 2) :
          weightedReadout (firstColumns rate b u) p i = p 0 * firstColumns rate b u 0 i := by
        apply Finset.sum_eq_single 0
        · intro j _ hj
          rw [another_column rate b u hb hu j i (hpos j hj) (hgap j hj), mul_zero]
        · simp
      have heq (i : Fin 2) : p 0 * firstColumns rate b u 0 i = r i := by
        rw [← hsumOne]
        exact sub_eq_zero.mp (abs_nonpos_iff.mp (hfit i))
      have hpx : r 0 = (p 0 * g) * sinh (t u) := by
        rw [← heq 0, hx _ hu, mul_assoc]
      have hpy : r 1 = (p 0 * g) * sinh (t u + d) := by
        rw [← heq 1, hy _ hu, mul_assoc]
      have hf : hyperbolaForm d (r 0) (r 1) = (p 0 * g)^2 * sinh d^2 := by
        rw [hpx, hpy, hyperbola_form_sinh]
      have hm : hyperbolaForm d (r 0) (r 1) = (g * cosh d)^2 * sinh d^2 := by
        rw [hrx, hry, hyperbola_form_sinh]
      have hg : 0 < g := gain_positive
      have hscale : p 0 * g < g * cosh d := by
        calc
          p 0 * g ≤ 1 * g := mul_le_mul_of_nonneg_right hp1 hg.le
          _ < g * cosh d := by
            rw [one_mul, mul_comm]
            exact lt_mul_of_one_lt_left hg hcosh
      have hsq : (p 0 * g)^2 < (g * cosh d)^2 := by
        exact pow_lt_pow_left₀ hscale (mul_nonneg (hp 0) hg.le) (by norm_num)
      exact (mul_lt_mul_of_pos_right hsq (pow_pos hs 2)).ne (hf.symm.trans hm)
    exact ⟨hn, (no_fit_iff_separates _ _ le_rfl).mp hn⟩
  · intro w
    by_cases h : Separates (firstColumns rate b (-b)) r w 0
    · right
      intro h'
      have hl := h 0
      have hr := h' 0
      have haverage : pairing w r =
          (pairing w (firstColumns rate b (-b) 0) + pairing w (firstColumns rate b b 0)) / 2 := by
        simp [pairing, r, endpointMidpoint, Fin.sum_univ_two]
        ring
      simp only [zero_mul, add_zero] at hl hr
      linarith
    · exact Or.inl h


end

end D5.S3.Geometry.ProbabilityTransport.ClockOffsetMidpoint
