import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Half-log bounds for the one-prime comparison root

Draft for Lean 4.35.0 and Mathlib v4.35.0, following the half-log root and
deletion estimates in `robin-ca-envelope-20261130-pro-answer.txt` for
<https://github.com/the-omega-institute/trureturing-requests/issues/766#issuecomment-7275814913>.
The midpoint estimate uses two applications of the strict logarithm bound and
Jensen's inequality for `Real.log`.
-/

set_option autoImplicit false

namespace RobinHalfLogRootDraft

open Real Set

private theorem log_sub_log_gt_midpoint {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) / ((a + b) / 2) < log b - log a := by
  have hb : 0 < b := ha.trans hab
  have hgap : 0 < (b - a) / a := div_pos (sub_pos.mpr hab) ha
  have hmid : 0 < (a + b) / 2 := div_pos (add_pos ha hb) (by norm_num)
  have hden : 0 < (b - a) / a + 2 := add_pos hgap (by norm_num)
  have harg : 1 + (b - a) / a = b / a := by
    field_simp [ha.ne'] <;> ring
  calc
    (b - a) / ((a + b) / 2) = 2 * ((b - a) / a) / ((b - a) / a + 2) := by
      apply (div_eq_div_iff hmid.ne' hden.ne').2
      field_simp [ha.ne'] <;> ring
    _ < log (1 + (b - a) / a) := Real.lt_log_one_add_of_pos hgap
    _ = log b - log a := by rw [harg, Real.log_div hb.ne' ha.ne']

/-- The log-log increment strictly exceeds the interval length times its
derivative at the midpoint. -/
theorem loglog_midpoint_lt {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    (b - a) / (((a + b) / 2) * log ((a + b) / 2)) < log (log b) - log (log a) := by
  have hb : 1 < b := ha.trans hab
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hb0 : 0 < b := zero_lt_one.trans hb
  let m : ℝ := (a + b) / 2
  let logMean : ℝ := (log a + log b) / 2
  have hla : 0 < log a := Real.log_pos ha
  have hlb : 0 < log b := Real.log_pos hb
  have hm : 0 < m := by dsimp only [m]; positivity
  have hlogMean : 0 < logMean := by dsimp only [logMean]; positivity
  have hJensen : logMean ≤ log m := by
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hmid (x y : ℝ) : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (show a ∈ Ioi (0 : ℝ) from ha0)
      (show b ∈ Ioi (0 : ℝ) from hb0) hhalf hhalf hsum
    simpa only [smul_eq_mul, hmid, logMean, m] using h
  change (b - a) / (m * log m) < log (log b) - log (log a)
  calc
    (b - a) / (m * log m) = (b - a) / m / log m := div_mul_eq_div_div _ _ _
    _ ≤ (b - a) / m / logMean :=
      div_le_div_of_nonneg_left (div_nonneg (sub_nonneg.mpr hab.le) hm.le) hlogMean hJensen
    _ < (log b - log a) / logMean :=
      div_lt_div_of_pos_right (log_sub_log_gt_midpoint ha0 hab) hlogMean
    _ < log (log b) - log (log a) :=
      log_sub_log_gt_midpoint hla (Real.log_lt_log ha0 hab)

private theorem deletion_price_gap {p : ℝ} (hp : 0 < p) :
    1 / (2 * p * (p + 1)) < 1 / p - log (1 + 1 / p) := by
  let x : ℝ := 1 / p
  have hx : 0 < x := one_div_pos.mpr hp
  have hx1 : 1 < 1 + x := by linarith only [hx]
  have hx0 : 0 < 1 + x := zero_lt_one.trans hx1
  have hs := Real.self_lt_sinh_iff.mpr (Real.log_pos hx1)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hx0] at hs
  have hpx : p * (1 + x) = p + 1 := by
    dsimp only [x]
    field_simp [hp.ne'] <;> ring
  have hp1 : 0 < p + 1 := by positivity
  have hinv : (1 + x)⁻¹ = p / (p + 1) := by
    apply (eq_div_iff hp1.ne').2
    rw [← hpx]
    field_simp [hx0.ne'] <;> ring
  have hidentity : 1 / (2 * p * (p + 1)) = x - ((1 + x) - (1 + x)⁻¹) / 2 := by
    rw [hinv]
    dsimp only [x]
    field_simp [hp.ne', hp1.ne'] <;> ring
  change _ < x - log (1 + x)
  rw [hidentity]
  exact sub_lt_sub_left hs x

/-- The analytic gain after deleting a factor of logarithmic length `log p`
from height `X`, when the midpoint is at most `p`. -/
theorem deletion_log_margin {p X : ℝ} (hp : 1 < p) (hX : 1 < X - log p)
    (hcap : X ≤ p + log p / 2) :
    1 / (2 * p * (p + 1)) < log (log X) - log (log (X - log p)) - log (1 + 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpLog : 0 < log p := Real.log_pos hp
  let a : ℝ := X - log p
  let m : ℝ := (a + X) / 2
  have ha : 1 < a := hX
  have haX : a < X := by dsimp only [a]; linarith only [hpLog]
  have hm1 : 1 < m := by dsimp only [m]; linarith only [ha, haX]
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hmp : m ≤ p := by dsimp only [m, a]; linarith only [hcap]
  have hmlog : 0 < log m := Real.log_pos hm1
  have hden : m * log m ≤ p * log p :=
    mul_le_mul hmp (Real.log_le_log hm0 hmp) hmlog.le hp0.le
  have hgap : X - a = log p := by dsimp only [a]; ring
  have hratio : 1 / p ≤ (X - a) / (m * log m) := by
    rw [hgap]
    calc
      1 / p = log p / (p * log p) := by field_simp [hp0.ne', hpLog.ne'] <;> ring
      _ ≤ log p / (m * log m) :=
        div_le_div_of_nonneg_left hpLog.le (mul_pos hm0 hmlog) hden
  have hstep : 1 / p < log (log X) - log (log a) :=
    hratio.trans_lt (loglog_midpoint_lt ha haX)
  exact (deletion_price_gap hp0).trans (sub_lt_sub_right hstep _)

/-- Any root above one lies strictly above the half-log lower endpoint. -/
theorem half_log_root_lower {p u : ℝ} (hp : 1 < p) (hu : 1 < u)
    (hroot : u ^ ((1 : ℝ) + 1 / p) = u + log p) : p - log p / 2 < u := by
  by_contra! hle
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hX : 1 < u + log p - log p := by simpa only [add_sub_cancel_right] using hu
  have hcap : u + log p ≤ p + log p / 2 := by linarith only [hle]
  have hmargin := deletion_log_margin hp hX hcap
  have hlog : log (u + log p) = (1 + 1 / p) * log u := by
    rw [← hroot, Real.log_rpow hu0]
  have hcoef : 0 < 1 + 1 / p := by positivity
  rw [add_sub_cancel_right, hlog, Real.log_mul hcoef.ne' (Real.log_pos hu).ne'] at hmargin
  have hpos : 0 < 1 / (2 * p * (p + 1)) := by positivity
  linarith only [hmargin, hpos]

private noncomputable def displacement (p t : ℝ) : ℝ := t ^ ((1 : ℝ) + 1 / p) - t

private theorem displacement_eq {p t : ℝ} (ht : 0 < t) :
    displacement p t = t * (exp (log t / p) - 1) := by
  rw [displacement, Real.rpow_add ht, Real.rpow_one, Real.rpow_def_of_pos ht]
  simp only [div_eq_mul_inv, one_mul, mul_sub, mul_one]

private theorem displacement_strictMonoOn {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (displacement p) (Ioi 1) := by
  intro a ha b hb hab
  have ha0 : 0 < a := zero_lt_one.trans (show 1 < a from ha)
  have hb0 : 0 < b := ha0.trans hab
  have hexp : exp (log a / p) < exp (log b / p) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (Real.log_lt_log ha0 hab) hp)
  have hnonneg : 0 ≤ exp (log b / p) - 1 := by
    exact sub_nonneg.mpr (Real.one_le_exp (div_nonneg (Real.log_pos hb).le hp.le))
  rw [displacement_eq ha0, displacement_eq hb0]
  calc
    _ < a * (exp (log b / p) - 1) := mul_lt_mul_of_pos_left (sub_lt_sub_right hexp 1) ha0
    _ ≤ _ := mul_le_mul_of_nonneg_right hab.le hnonneg

private theorem log_lt_displacement_at_p {p : ℝ} (hp : 1 < p) :
    log p < displacement p p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hv : 0 < log p / p := div_pos (Real.log_pos hp) hp0
  rw [displacement_eq hp0]
  calc
    log p = p * (log p / p) := by field_simp [hp0.ne']
    _ < p * (exp (log p / p) - 1) := by
      apply mul_lt_mul_of_pos_left _ hp0
      linarith only [Real.add_one_lt_exp hv.ne']

/-- Raise the exponential tangent inequality at `h / n - 1` to the `n`th power. -/
private theorem pow_lt_scaled_exp {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (hn : n ≠ 0) :
    h ^ n < (n : ℝ) ^ n * (exp h / (8 / 3 : ℝ) ^ n) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have harg : (n : ℝ) * (h / (n : ℝ) - 1) = h - (n : ℝ) := by
    field_simp [hn0.ne'] <;> ring
  have hbase : h ≤ (n : ℝ) * exp (h / (n : ℝ) - 1) := by
    calc
      h = (n : ℝ) * (h / (n : ℝ) - 1 + 1) := by field_simp [hn0.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn0.le
  have he : (8 / 3 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hePow : (8 / 3 : ℝ) ^ n < (exp 1) ^ n :=
    pow_lt_pow_left₀ he (by norm_num) hn
  have hen : exp (n : ℝ) = (exp 1) ^ n := by
    simpa only [mul_one] using Real.exp_nat_mul (1 : ℝ) n
  calc
    h ^ n ≤ ((n : ℝ) * exp (h / (n : ℝ) - 1)) ^ n := pow_le_pow_left₀ hh hbase n
    _ = (n : ℝ) ^ n * exp (h - (n : ℝ)) := by rw [mul_pow, ← Real.exp_nat_mul, harg]
    _ < _ := by
      rw [Real.exp_sub, hen]
      exact mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_left (Real.exp_pos h) (pow_pos (by norm_num) _) hePow)
        (pow_pos hn0 _)

private theorem log_lt_displacement_at_upper_endpoint {p : ℝ} (hp : 1 < p)
    (hh : 1 < log p) : log p < displacement p (p - log p / 2 + 1 / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let h : ℝ := log p
  let d : ℝ := (h - 1) / 2
  let y : ℝ := p - d
  let L : ℝ := log y
  change 1 < h at hh
  have hh0 : 0 < h := zero_lt_one.trans hh
  have hpLog : h < p - 1 := Real.log_lt_sub_one_of_pos hp0 hp.ne'
  have hy1 : 1 < y := by dsimp only [y, d]; linarith only [hpLog, hp]
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hendpoint : p - log p / 2 + 1 / 2 = y := by dsimp only [y, d, h]; ring
  rw [hendpoint, displacement_eq hy0]
  change h < y * (exp (L / p) - 1)

  -- Use the logarithm of y/p to bound the linear and quadratic terms in log y.
  have hlogRatio : log (y / p) = L - h := Real.log_div hy0.ne' hp0.ne'
  have hratio : y * (1 - (y / p)⁻¹) = -d := by
    rw [inv_div]
    calc
      y * (1 - p / y) = y - p := by field_simp [hy0.ne'] <;> ring
      _ = -d := by dsimp only [y]; ring
  have hlog : -d ≤ y * (L - h) := by
    have hbound := Real.one_sub_inv_le_log_of_pos (div_pos hy0 hp0)
    rw [hlogRatio] at hbound
    have hscaled := mul_le_mul_of_nonneg_left hbound hy0.le
    rwa [hratio] at hscaled
  have hlinear : y * h - d ≤ y * L := by nlinarith only [hlog]
  have hquadratic : y * h ^ 2 - 2 * h * d ≤ y * L ^ 2 := by
    have hscale := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * h by positivity)
    nlinarith only [hscale, mul_nonneg hy0.le (sq_nonneg (L - h))]

  have htwo : h ^ 2 < (9 / 16 : ℝ) * exp h := by
    calc
      h ^ 2 < (2 : ℝ) ^ 2 * (exp h / (8 / 3 : ℝ) ^ 2) :=
        pow_lt_scaled_exp hh0.le 2 (by decide)
      _ = _ := by ring
  have hthree : h ^ 3 < (729 / 512 : ℝ) * exp h := by
    calc
      h ^ 3 < (3 : ℝ) ^ 3 * (exp h / (8 / 3 : ℝ) ^ 3) :=
        pow_lt_scaled_exp hh0.le 3 (by decide)
      _ = _ := by ring
  have hexp : exp h = p := Real.exp_log hp0
  rw [hexp] at htwo hthree
  have hpoly : h ^ 3 + h ^ 2 < 2 * p := by nlinarith only [htwo, hthree, hp0]
  have hbudget : d * (h ^ 2 + 2 * h) < p := by
    dsimp only [d]
    nlinarith only [hpoly, hh0]

  -- Clear the denominator in the quadratic lower bound for the displacement.
  have hden : 0 < 2 * p ^ 2 := by positivity
  have hbalance :
      2 * p * (y * h - d) + (y * h ^ 2 - 2 * h * d) - h * (2 * p ^ 2) =
        p - d * (h ^ 2 + 2 * h) := by
    dsimp only [y, d]
    ring
  have hbelow : h < (2 * p * (y * h - d) + (y * h ^ 2 - 2 * h * d)) / (2 * p ^ 2) := by
    apply (lt_div_iff₀ hden).2
    apply sub_pos.mp
    rw [hbalance]
    exact sub_pos.mpr hbudget
  have hv : 0 ≤ L / p := div_nonneg (Real.log_pos hy1).le hp0.le
  calc
    h < (2 * p * (y * h - d) + (y * h ^ 2 - 2 * h * d)) / (2 * p ^ 2) := hbelow
    _ ≤ (2 * p * (y * L) + y * L ^ 2) / (2 * p ^ 2) :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hlinear (by positivity)) hquadratic) hden.le
    _ = y * (L / p + (L / p) ^ 2 / 2) := by field_simp [hp0.ne'] <;> ring
    _ ≤ y * (exp (L / p) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hy0.le
      linarith only [Real.quadratic_le_exp_of_nonneg hv]

/-- Any root above one lies strictly below the half-log upper endpoint. -/
theorem half_log_root_upper {p u : ℝ} (hp : 1 < p) (hu : 1 < u)
    (hroot : u ^ ((1 : ℝ) + 1 / p) = u + log p) : u < p - log p / 2 + 1 / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrootValue : displacement p u = log p := by rw [displacement, hroot]; ring
  have hmono := displacement_strictMonoOn hp0
  by_cases hh : log p ≤ 1
  · have hup : u < p := (hmono.lt_iff_lt (show u ∈ Ioi (1 : ℝ) from hu)
        (show p ∈ Ioi (1 : ℝ) from hp)).1 (by
          rw [hrootValue]
          exact log_lt_displacement_at_p hp)
    exact hup.trans_le (by linarith only [hh])
  · have hend : 1 < p - log p / 2 + 1 / 2 := by
      linarith only [Real.log_lt_sub_one_of_pos hp0 hp.ne', hp]
    apply (hmono.lt_iff_lt (show u ∈ Ioi (1 : ℝ) from hu)
      (show p - log p / 2 + 1 / 2 ∈ Ioi (1 : ℝ) from hend)).1
    rw [hrootValue]
    exact log_lt_displacement_at_upper_endpoint hp (lt_of_not_ge hh)

/-- The half-log bracket for the positive one-prime comparison root. -/
theorem half_log_root_bounds {p u : ℝ} (hp : 1 < p) (hu : 1 < u)
    (hroot : u ^ ((1 : ℝ) + 1 / p) = u + log p) :
    p - log p / 2 < u ∧ u < p - log p / 2 + 1 / 2 :=
  ⟨half_log_root_lower hp hu hroot, half_log_root_upper hp hu hroot⟩

end RobinHalfLogRootDraft
