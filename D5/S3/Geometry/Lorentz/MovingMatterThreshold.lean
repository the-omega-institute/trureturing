/- GID: D5/S3/Geometry/Lorentz/MovingMatterThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/MovingMatterThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fixed two-species pencil has positive combined radial curvature at every stationary mixed split despite a nonconvex light mode. -/

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.MovingMatterThreshold

noncomputable section


/-- The squared comparison for the upper bound on the light radial velocity. -/
private def lightVelocityPolynomial (u : ℝ) : ℝ :=
  let A := 48 * u ^ 2 + 13 * u - 48
  let B := 1 + u ^ 2
  let L := 3 * u ^ 2 + 10 * u - 9
  let P := u ^ 2 + 3
  484 * L * B ^ 2 - 25 * A * P ^ 2

/-- The squared comparison for the negative term of the light radial curvature. -/
private def lightCurvaturePolynomial (u : ℝ) : ℝ :=
  let A := 48 * u ^ 2 + 13 * u - 48
  let B := 1 + u ^ 2
  let L := 3 * u ^ 2 + 10 * u - 9
  4 * L * B ^ 6 - A ^ 2 * u ^ 5

/-- The squared comparison for the lower bound on the heavy radial curvature. -/
private def heavyCurvaturePolynomial (u : ℝ) : ℝ :=
  let A := 48 * u ^ 2 + 13 * u - 48
  let B := 1 + u ^ 2
  let H := 9 * u ^ 2 + 10 * u - 3
  let R := 3 * u ^ 2 + 1
  let N := 48 * H * R * B ^ 2 - 3 * A * R ^ 2 * B + 8 * A * H * u ^ 2
  u * N ^ 2 - 256 * H ^ 3 * B ^ 6

-- Clearing denominators in the Bernstein expansion on [6/7, 2] gives the
-- positive sums below. Ring normalization checks each polynomial identity.

private theorem lightVelocityPolynomial_pos_on_interval (u : ℝ) (hu : (6 : ℝ) / 7 ≤ u)
    (hu' : u ≤ 2) : 0 < lightVelocityPolynomial u := by
  rcases lt_or_eq_of_le hu' with hlt | rfl
  · have h₁ : 0 ≤ 7 * u - 6 := by linarith only [hu]
    have h₂ : 0 < 14 - 7 * u := by linarith only [hlt]
    have identity : 4405854208 * lightVelocityPolynomial u =
      52790550 * (7 * u - 6) ^ 0 * (14 - 7 * u) ^ 6 +
      210122780 * (7 * u - 6) ^ 1 * (14 - 7 * u) ^ 5 +
      404528194 * (7 * u - 6) ^ 2 * (14 - 7 * u) ^ 4 +
      1037466024 * (7 * u - 6) ^ 3 * (14 - 7 * u) ^ 3 +
      2415364154 * (7 * u - 6) ^ 4 * (14 - 7 * u) ^ 2 +
      2792987260 * (7 * u - 6) ^ 5 * (14 - 7 * u) ^ 1 +
      1177330350 * (7 * u - 6) ^ 6 * (14 - 7 * u) ^ 0 := by
      unfold lightVelocityPolynomial
      ring
    apply (mul_pos_iff_of_pos_left (by norm_num : 0 < (4405854208 : ℝ))).mp
    rw [identity]
    positivity
  · norm_num [lightVelocityPolynomial]

private theorem lightVelocityPolynomial_pos (u : ℝ) (hu : (6 : ℝ) / 7 ≤ u) :
    0 < lightVelocityPolynomial u := by
  by_cases hu' : u ≤ 2
  · exact lightVelocityPolynomial_pos_on_interval u hu hu'
  · have hshift : 0 ≤ u - 2 := by linarith only [lt_of_not_ge hu']
    have identity : lightVelocityPolynomial u =
      70050 * (u - 2) ^ 0 +
      222355 * (u - 2) ^ 1 +
      278352 * (u - 2) ^ 2 +
      169034 * (u - 2) ^ 3 +
      52818 * (u - 2) ^ 4 +
      7539 * (u - 2) ^ 5 +
      252 * (u - 2) ^ 6 := by
      unfold lightVelocityPolynomial
      ring
    rw [identity]
    positivity

private theorem lightCurvaturePolynomial_pos_on_interval (u : ℝ) (hu : (6 : ℝ) / 7 ≤ u)
    (hu' : u ≤ 2) : 0 < lightCurvaturePolynomial u := by
  rcases lt_or_eq_of_le hu' with hlt | rfl
  · have h₁ : 0 ≤ 7 * u - 6 := by linarith only [hu]
    have h₂ : 0 < 14 - 7 * u := by linarith only [hlt]
    have identity : 2982856619293778479415296 * lightCurvaturePolynomial u =
      130452905982012 * (7 * u - 6) ^ 0 * (14 - 7 * u) ^ 14 +
      4098518901754760 * (7 * u - 6) ^ 1 * (14 - 7 * u) ^ 13 +
      50525037050551700 * (7 * u - 6) ^ 2 * (14 - 7 * u) ^ 12 +
      346690762827502800 * (7 * u - 6) ^ 3 * (14 - 7 * u) ^ 11 +
      1516496960380552220 * (7 * u - 6) ^ 4 * (14 - 7 * u) ^ 10 +
      4520401164817804280 * (7 * u - 6) ^ 5 * (14 - 7 * u) ^ 9 +
      9525025192272174228 * (7 * u - 6) ^ 6 * (14 - 7 * u) ^ 8 +
      14543913569149905248 * (7 * u - 6) ^ 7 * (14 - 7 * u) ^ 7 +
      16595409506803777748 * (7 * u - 6) ^ 8 * (14 - 7 * u) ^ 6 +
      15057924751569536760 * (7 * u - 6) ^ 9 * (14 - 7 * u) ^ 5 +
      11993323391372240988 * (7 * u - 6) ^ 10 * (14 - 7 * u) ^ 4 +
      8736106534504159440 * (7 * u - 6) ^ 11 * (14 - 7 * u) ^ 3 +
      5155518778428041940 * (7 * u - 6) ^ 12 * (14 - 7 * u) ^ 2 +
      1974966210334206600 * (7 * u - 6) ^ 13 * (14 - 7 * u) ^ 1 +
      347724969449682300 * (7 * u - 6) ^ 14 * (14 - 7 * u) ^ 0 := by
      unfold lightCurvaturePolynomial
      ring
    apply (mul_pos_iff_of_pos_left (by norm_num : 0 < (2982856619293778479415296 : ℝ))).mp
    rw [identity]
    positivity
  · norm_num [lightCurvaturePolynomial]

private theorem lightCurvaturePolynomial_pos (u : ℝ) (hu : (6 : ℝ) / 7 ≤ u) :
    0 < lightCurvaturePolynomial u := by
  by_cases hu' : u ≤ 2
  · exact lightCurvaturePolynomial_pos_on_interval u hu hu'
  · have hshift : 0 ≤ u - 2 := by linarith only [lt_of_not_ge hu']
    have identity : lightCurvaturePolynomial u =
      512700 * (u - 2) ^ 0 +
      3732600 * (u - 2) ^ 1 +
      12557460 * (u - 2) ^ 2 +
      25340640 * (u - 2) ^ 3 +
      34046772 * (u - 2) ^ 4 +
      32252820 * (u - 2) ^ 5 +
      22322822 * (u - 2) ^ 6 +
      11544631 * (u - 2) ^ 7 +
      4516884 * (u - 2) ^ 8 +
      1340104 * (u - 2) ^ 9 +
      298460 * (u - 2) ^ 10 +
      48528 * (u - 2) ^ 11 +
      5444 * (u - 2) ^ 12 +
      376 * (u - 2) ^ 13 +
      12 * (u - 2) ^ 14 := by
      unfold lightCurvaturePolynomial
      ring
    rw [identity]
    positivity

private theorem heavyCurvaturePolynomial_pos (u : ℝ) (hu : (6 : ℝ) / 7 ≤ u)
    (hu' : u ≤ 2) : 0 < heavyCurvaturePolynomial u := by
  rcases lt_or_eq_of_le hu' with hlt | rfl
  · have h₁ : 0 ≤ 7 * u - 6 := by linarith only [hu]
    have h₂ : 0 < 14 - 7 * u := by linarith only [hlt]
    have identity : 29334891491018187280695810850816 * heavyCurvaturePolynomial u =
      23378685030750336090408 * (7 * u - 6) ^ 0 * (14 - 7 * u) ^ 18 +
      793578450438930988799856 * (7 * u - 6) ^ 1 * (14 - 7 * u) ^ 17 +
      12736573933847767637388552 * (7 * u - 6) ^ 2 * (14 - 7 * u) ^ 16 +
      128104661018524958868118144 * (7 * u - 6) ^ 3 * (14 - 7 * u) ^ 15 +
      903008356289293960580112672 * (7 * u - 6) ^ 4 * (14 - 7 * u) ^ 14 +
      4729157227976373683837419584 * (7 * u - 6) ^ 5 * (14 - 7 * u) ^ 13 +
      19041741680181459612334694432 * (7 * u - 6) ^ 6 * (14 - 7 * u) ^ 12 +
      60192390646516710088673378688 * (7 * u - 6) ^ 7 * (14 - 7 * u) ^ 11 +
      151242783452213223088549880880 * (7 * u - 6) ^ 8 * (14 - 7 * u) ^ 10 +
      303950372684662192232996715680 * (7 * u - 6) ^ 9 * (14 - 7 * u) ^ 9 +
      489090411450361965026593263600 * (7 * u - 6) ^ 10 * (14 - 7 * u) ^ 8 +
      627725339273800223920025745792 * (7 * u - 6) ^ 11 * (14 - 7 * u) ^ 7 +
      636726953792289594991334003104 * (7 * u - 6) ^ 12 * (14 - 7 * u) ^ 6 +
      502403855173548134214232856640 * (7 * u - 6) ^ 13 * (14 - 7 * u) ^ 5 +
      300689941102401395593015742880 * (7 * u - 6) ^ 14 * (14 - 7 * u) ^ 4 +
      131156050541415444456778527360 * (7 * u - 6) ^ 15 * (14 - 7 * u) ^ 3 +
      39005066830900170281853671400 * (7 * u - 6) ^ 16 * (14 - 7 * u) ^ 2 +
      6981356513305538478257900400 * (7 * u - 6) ^ 17 * (14 - 7 * u) ^ 1 +
      554750321518492458858832200 * (7 * u - 6) ^ 18 * (14 - 7 * u) ^ 0 := by
      unfold heavyCurvaturePolynomial
      ring
    apply (mul_pos_iff_of_pos_left (by norm_num : 0 < (29334891491018187280695810850816 : ℝ))).mp
    rw [identity]
    positivity
  · norm_num [heavyCurvaturePolynomial]



/-- The trace-free spectral coordinate of the two-species pencil. -/
private def offset (r : ℝ) : ℝ := r ^ 2 - 13 / 16

private def gap (r : ℝ) : ℝ := Real.sqrt (offset r ^ 2 + 36)

private theorem gap_pos (r : ℝ) : 0 < gap r :=
  Real.sqrt_pos.2 (by nlinarith only [sq_nonneg (offset r)])

private theorem gap_sq (r : ℝ) : gap r ^ 2 = offset r ^ 2 + 36 :=
  Real.sq_sqrt (by positivity)

private theorem gap_ge (r : ℝ) : 6 ≤ gap r := by
  apply (sq_le_sq₀ (by norm_num) (gap_pos r).le).1
  rw [gap_sq]
  nlinarith only [sq_nonneg (offset r)]

private theorem offset_abs_lt (r : ℝ) : |offset r| < gap r := by
  apply (sq_lt_sq₀ (abs_nonneg _) (gap_pos r).le).1
  rw [sq_abs, gap_sq]
  linarith

/-- Squared frequency for the heavy (true) or light (false) mode. -/
private def frequencySq (heavy : Bool) (r : ℝ) : ℝ :=
  5 / 2 + offset r / 2 + (if heavy then gap r / 4 else -(gap r / 4))

/-- Radial energy of the heavy (true) or light (false) mode. -/
def energy (heavy : Bool) (r : ℝ) : ℝ := Real.sqrt (frequencySq heavy r)

private theorem gap_upper (r : ℝ) : gap r ≤ 6 + |offset r| := by
  apply (sq_le_sq₀ (gap_pos r).le (by positivity)).1
  rw [gap_sq, add_sq, sq_abs]
  nlinarith only [abs_nonneg (offset r)]

private theorem frequencySq_pos (heavy : Bool) (r : ℝ) : 0 < frequencySq heavy r := by
  have off : -(13 / 16 : ℝ) ≤ offset r := by unfold offset; nlinarith [sq_nonneg r]
  have upper := gap_upper r
  cases heavy
  · by_cases ht : 0 ≤ offset r
    · rw [abs_of_nonneg ht] at upper
      simp [frequencySq]
      linarith
    · rw [abs_of_neg (lt_of_not_ge ht)] at upper
      simp [frequencySq]
      linarith
  · simp [frequencySq]
    linarith [gap_pos r]

private theorem energy_pos (heavy : Bool) (r : ℝ) : 0 < energy heavy r :=
  Real.sqrt_pos.2 (frequencySq_pos heavy r)

private theorem energy_sq (heavy : Bool) (r : ℝ) : energy heavy r ^ 2 = frequencySq heavy r :=
  Real.sq_sqrt (frequencySq_pos heavy r).le

private def sign (heavy : Bool) : ℝ := if heavy then 1 else -1

private def gradient (heavy : Bool) (r : ℝ) : ℝ :=
  1 / 2 + sign heavy * (offset r / (4 * gap r))

private def gradientSlope (heavy : Bool) (r : ℝ) : ℝ :=
  sign heavy * (9 / gap r ^ 3)

/-- The radial group velocity. -/
private def velocity (heavy : Bool) (r : ℝ) : ℝ := r * gradient heavy r / energy heavy r

/-- The second radial derivative of the energy. -/
private def curvature (heavy : Bool) (r : ℝ) : ℝ :=
  (gradient heavy r * (frequencySq heavy r - r ^ 2 * gradient heavy r) +
    2 * r ^ 2 * frequencySq heavy r * gradientSlope heavy r) / energy heavy r ^ 3

private theorem gradient_pos (heavy : Bool) (r : ℝ) : 0 < gradient heavy r := by
  have off := abs_lt.mp (offset_abs_lt r)
  have hpos : 0 < 4 * gap r := by positivity [gap_pos r]
  have upper : offset r / (4 * gap r) < 1 / 4 := (div_lt_iff₀ hpos).2 (by linarith [off.2])
  have lower : -(1 / 4 : ℝ) < offset r / (4 * gap r) := (lt_div_iff₀ hpos).2 (by linarith [off.1])
  cases heavy <;> simp [gradient, sign] <;> linarith

private theorem hasDerivAt_offset (r : ℝ) : HasDerivAt offset (2 * r) r := by
  unfold offset
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, id_eq, mul_one] using
    ((hasDerivAt_id r).pow 2).sub_const (13 / 16 : ℝ)

private theorem hasDerivAt_gap (r : ℝ) :
    HasDerivAt gap (2 * r * offset r / gap r) r := by
  have argument_pos : 0 < offset r ^ 2 + 36 := by positivity
  have hrad : HasDerivAt (fun x => offset x ^ 2 + 36) (2 * offset r * (2 * r)) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] using
      ((hasDerivAt_offset r).pow 2).add_const 36
  apply (hrad.sqrt argument_pos.ne').congr_deriv
  change _ / (2 * gap r) = _
  have hne := (gap_pos r).ne'
  field_simp

private theorem hasDerivAt_frequencySq (heavy : Bool) (r : ℝ) :
    HasDerivAt (frequencySq heavy) (2 * r * gradient heavy r) r := by
  have hoffset := HasDerivAt.div_const (hasDerivAt_offset r) 2
  have hgap := HasDerivAt.div_const (hasDerivAt_gap r) 4
  cases heavy
  · have h := HasDerivAt.sub (hoffset.const_add (5 / 2)) hgap
    apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => ?_)) |>.congr_deriv
    · simp [gradient, sign]; ring
    · simp [frequencySq, sub_eq_add_neg]
  · have h := HasDerivAt.add (hoffset.const_add (5 / 2)) hgap
    apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x => ?_)) |>.congr_deriv
    · simp [gradient, sign]; ring
    · simp [frequencySq]

private theorem hasDerivAt_energy (heavy : Bool) (r : ℝ) :
    HasDerivAt (energy heavy) (velocity heavy r) r := by
  apply ((hasDerivAt_frequencySq heavy r).sqrt (frequencySq_pos heavy r).ne').congr_deriv
  change _ / (2 * energy heavy r) = r * gradient heavy r / energy heavy r
  have hne := (energy_pos heavy r).ne'
  field_simp

private theorem hasDerivAt_gradient (heavy : Bool) (r : ℝ) :
    HasDerivAt (gradient heavy) (2 * r * gradientSlope heavy r) r := by
  have h := HasDerivAt.div (hasDerivAt_offset r) (HasDerivAt.const_mul 4 (hasDerivAt_gap r))
    (by have := gap_pos r; positivity)
  apply ((HasDerivAt.const_mul (sign heavy) h).const_add (1 / 2)).congr_deriv
  simp only [gradientSlope]
  have hne := (gap_pos r).ne'
  field_simp
  linear_combination (r * sign heavy) * gap_sq r

private theorem hasDerivAt_velocity (heavy : Bool) (r : ℝ) :
    HasDerivAt (velocity heavy) (curvature heavy r) r := by
  have numerator := HasDerivAt.mul (hasDerivAt_id r) (hasDerivAt_gradient heavy r)
  apply (numerator.div (hasDerivAt_energy heavy r) (energy_pos heavy r).ne').congr_deriv
  simp only [curvature, Pi.mul_apply, id_eq, velocity]
  rw [← energy_sq heavy r]
  have hne := (energy_pos heavy r).ne'
  field_simp
  ring

private def ratio (r : ℝ) : ℝ := (gap r + offset r) / 6

private theorem ratio_pos (r : ℝ) : 0 < ratio r := by
  have := (abs_lt.mp (offset_abs_lt r)).1
  unfold ratio
  linarith

private theorem ratio_mul (r : ℝ) : ratio r * (gap r - offset r) = 6 := by
  unfold ratio
  linear_combination (gap_sq r) / 6

private theorem offset_ratio (r : ℝ) : offset r = 3 * (ratio r - 1 / ratio r) := by
  have h := ratio_mul r
  have hn := (ratio_pos r).ne'
  field_simp
  have hsum : gap r + offset r = 6 * ratio r := by unfold ratio; ring
  linear_combination (h - ratio r * hsum) / (-2)

private theorem gap_ratio (r : ℝ) : gap r = 3 * (1 + ratio r ^ 2) / ratio r := by
  have h := ratio_mul r
  have hn := (ratio_pos r).ne'
  field_simp
  have hsum : gap r + offset r = 6 * ratio r := by unfold ratio; ring
  linear_combination (h + ratio r * hsum) / 2

private theorem ratio_lower (r : ℝ) : (6 : ℝ) / 7 ≤ ratio r := by
  by_contra! h
  have hr := ratio_pos r
  have hi : (7 / 6 : ℝ) < 1 / ratio r := (lt_div_iff₀ hr).2 (by linarith)
  have ht := offset_ratio r
  unfold offset at ht
  nlinarith only [sq_nonneg r, ht, h, hi]

private theorem massContribution_pos (heavy : Bool) (r : ℝ) :
    0 < frequencySq heavy r - r ^ 2 * gradient heavy r := by
  have hd := gap_pos r
  have off := abs_lt.mp (offset_abs_lt r)
  have d6 := gap_ge r
  have hg := gap_sq r
  have ht : r ^ 2 = offset r + 13 / 16 := by unfold offset; ring
  have hbase : 0 < 4 * gap r := by positivity
  apply (mul_pos_iff_of_pos_right hbase).mp
  cases heavy
  · simp only [frequencySq, Bool.false_eq_true, ↓reduceIte, gradient, sign]
    rw [ht]
    field_simp
    nlinarith only [off.2, off.1, d6, hg]
  · simp only [frequencySq, ↓reduceIte, gradient, sign]
    rw [ht]
    field_simp
    nlinarith only [off.2, off.1, d6, hg]

private theorem curvature_heavy_pos (r : ℝ) : 0 < curvature true r := by
  have ep := energy_pos true r
  have gp := gradient_pos true r
  have fp := frequencySq_pos true r
  have mass := massContribution_pos true r
  have slope : 0 < gradientSlope true r := by
    simpa [gradientSlope, sign] using div_pos (by norm_num : (0 : ℝ) < 9) (pow_pos (gap_pos r) 3)
  unfold curvature
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos gp mass) (by positivity)) (pow_pos ep 3)

private theorem velocity_heavy_strictMono : StrictMono (velocity true) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_velocity true) curvature_heavy_pos

private def polyA (u : ℝ) := 48 * u ^ 2 + 13 * u - 48
private def polyB (u : ℝ) := 1 + u ^ 2
private def polyL (u : ℝ) := 3 * u ^ 2 + 10 * u - 9
private def polyH (u : ℝ) := 9 * u ^ 2 + 10 * u - 3
private def polyP (u : ℝ) := u ^ 2 + 3
private def polyR (u : ℝ) := 3 * u ^ 2 + 1
private def polyN (u : ℝ) :=
  48 * polyH u * polyR u * polyB u ^ 2 - 3 * polyA u * polyR u ^ 2 * polyB u +
    8 * polyA u * polyH u * u ^ 2

private theorem radius_ratio (r : ℝ) : r ^ 2 = polyA (ratio r) / (16 * ratio r) := by
  have ht := offset_ratio r
  have hn := (ratio_pos r).ne'
  unfold offset at ht
  dsimp [polyA]
  field_simp at ht ⊢
  linear_combination ht

private theorem frequencySq_ratio_light (r : ℝ) :
    frequencySq false r = polyL (ratio r) / (4 * ratio r) := by
  have hn := (ratio_pos r).ne'
  simp only [frequencySq, Bool.false_eq_true, ↓reduceIte]
  rw [offset_ratio r, gap_ratio r]
  dsimp [polyL]
  field_simp
  ring

private theorem frequencySq_ratio_heavy (r : ℝ) :
    frequencySq true r = polyH (ratio r) / (4 * ratio r) := by
  have hn := (ratio_pos r).ne'
  simp only [frequencySq, ↓reduceIte]
  rw [offset_ratio r, gap_ratio r]
  dsimp [polyH]
  field_simp
  ring

private theorem gradient_ratio_light (r : ℝ) :
    gradient false r = polyP (ratio r) / (4 * polyB (ratio r)) := by
  have hn := (ratio_pos r).ne'
  have hb : polyB (ratio r) ≠ 0 := (by dsimp [polyB]; positivity)
  simp only [gradient, sign, Bool.false_eq_true, ↓reduceIte]
  rw [offset_ratio r, gap_ratio r]
  dsimp [polyB, polyP] at *
  field_simp
  ring

private theorem gradient_ratio_heavy (r : ℝ) :
    gradient true r = polyR (ratio r) / (4 * polyB (ratio r)) := by
  have hn := (ratio_pos r).ne'
  have hb : polyB (ratio r) ≠ 0 := (by dsimp [polyB]; positivity)
  simp only [gradient, sign, ↓reduceIte]
  rw [offset_ratio r, gap_ratio r]
  dsimp [polyB, polyR] at *
  field_simp
  ring

private theorem gapCube_ratio (r : ℝ) :
    9 / gap r ^ 3 = ratio r ^ 3 / (3 * polyB (ratio r) ^ 3) := by
  have hn := (ratio_pos r).ne'
  have hb : polyB (ratio r) ≠ 0 := (by dsimp [polyB]; positivity)
  rw [gap_ratio r]
  change 9 / (3 * polyB (ratio r) / ratio r) ^ 3 = _
  field_simp
  ring

private theorem polyL_pos (r : ℝ) : 0 < polyL (ratio r) := by
  have h := frequencySq_pos false r
  rw [frequencySq_ratio_light] at h
  exact (div_pos_iff_of_pos_right (by positivity [ratio_pos r])).1 h

private theorem polyH_pos (r : ℝ) : 0 < polyH (ratio r) := by
  have h := frequencySq_pos true r
  rw [frequencySq_ratio_heavy] at h
  exact (div_pos_iff_of_pos_right (by positivity [ratio_pos r])).1 h

private theorem velocity_light_lt (r : ℝ) : velocity false r < 11 / 20 := by
  have hb : 0 < polyB (ratio r) := by dsimp [polyB]; positivity
  have hl := polyL_pos r
  have hr := ratio_pos r
  have difference :
      (11 / 20 : ℝ) ^ 2 - velocity false r ^ 2 =
        lightVelocityPolynomial (ratio r) / (1600 * polyL (ratio r) * polyB (ratio r) ^ 2) := by
    calc
      _ = (11 / 20 : ℝ) ^ 2 - (r ^ 2 * gradient false r ^ 2) / energy false r ^ 2 := by
        unfold velocity
        ring
      _ = _ := by
        rw [energy_sq, frequencySq_ratio_light, gradient_ratio_light, radius_ratio r]
        change _ = (484 * polyL (ratio r) * polyB (ratio r) ^ 2 -
          25 * polyA (ratio r) * polyP (ratio r) ^ 2) / _
        simp only [div_pow, div_div_eq_mul_div]
        field_simp [hb.ne', hl.ne', hr.ne']
        ring
  have positive := lightVelocityPolynomial_pos (ratio r) (ratio_lower r)
  have sqgap : 0 < (11 / 20 : ℝ) ^ 2 - velocity false r ^ 2 := by
    rw [difference]
    exact div_pos positive (by positivity)
  have habs : |velocity false r| < 11 / 20 :=
    (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).1 (by rw [sq_abs]; linarith)
  exact lt_of_le_of_lt (le_abs_self _) habs

private theorem curvature_light_gt (r : ℝ) : -(1 / 6 : ℝ) < curvature false r := by
  let negativeTerm := 2 * r ^ 2 * (9 / gap r ^ 3) / energy false r
  have hb : 0 < polyB (ratio r) := by dsimp [polyB]; positivity
  have hl := polyL_pos r
  have hr := ratio_pos r
  have difference :
      (1 / 6 : ℝ) ^ 2 - negativeTerm ^ 2 =
        lightCurvaturePolynomial (ratio r) / (144 * polyL (ratio r) * polyB (ratio r) ^ 6) := by
    calc
      _ = (1 / 6 : ℝ) ^ 2 - (2 * r ^ 2 * (9 / gap r ^ 3)) ^ 2 / energy false r ^ 2 := by
        dsimp only [negativeTerm]
        ring
      _ = _ := by
        rw [energy_sq, frequencySq_ratio_light, gapCube_ratio, radius_ratio r]
        change _ = (4 * polyL (ratio r) * polyB (ratio r) ^ 6 -
          polyA (ratio r) ^ 2 * ratio r ^ 5) / _
        simp only [div_pow, div_div_eq_mul_div]
        field_simp [hb.ne', hl.ne', hr.ne']
        ring
  have positive := lightCurvaturePolynomial_pos (ratio r) (ratio_lower r)
  have hnegative_nonneg : 0 ≤ negativeTerm := by
    dsimp [negativeTerm]
    positivity [gap_pos r, energy_pos false r]
  have under : negativeTerm < 1 / 6 := by
    apply (sq_lt_sq₀ hnegative_nonneg (by norm_num)).1
    have : 0 < (1 / 6 : ℝ) ^ 2 - negativeTerm ^ 2 := by
      rw [difference]
      exact div_pos positive (by positivity)
    linarith
  have positiveTerm : 0 <
      gradient false r * (frequencySq false r - r ^ 2 * gradient false r) / energy false r ^ 3 :=
    div_pos (mul_pos (gradient_pos false r) (massContribution_pos false r)) (by positivity [energy_pos false r])
  have split : curvature false r =
      gradient false r * (frequencySq false r - r ^ 2 * gradient false r) / energy false r ^ 3 -
      negativeTerm := by
    have hne := (energy_pos false r).ne'
    simp only [curvature, gradientSlope, sign, Bool.false_eq_true, ↓reduceIte, negativeTerm,
      ← energy_sq false r]
    field_simp
    ring
  rw [split]
  linarith

private theorem curvature_heavy_lower (r : ℝ) (upper : ratio r ≤ 2) : 1 / 6 < curvature true r := by
  have hb : 0 < polyB (ratio r) := by dsimp [polyB]; positivity
  have hh := polyH_pos r
  have hr := ratio_pos r
  have numerator :
      gradient true r * (frequencySq true r - r ^ 2 * gradient true r) +
      2 * r ^ 2 * frequencySq true r * gradientSlope true r =
        polyN (ratio r) / (768 * ratio r * polyB (ratio r) ^ 3) := by
    simp only [gradientSlope, sign, ↓reduceIte, one_mul]
    rw [frequencySq_ratio_heavy, gradient_ratio_heavy, radius_ratio, gapCube_ratio]
    dsimp only [polyN]
    field_simp
    ring
  have difference :
      curvature true r ^ 2 - (1 / 6 : ℝ) ^ 2 =
        heavyCurvaturePolynomial (ratio r) / (9216 * polyH (ratio r) ^ 3 * polyB (ratio r) ^ 6) := by
    rw [curvature, numerator, div_pow, show (energy true r ^ 3) ^ 2 = (energy true r ^ 2) ^ 3 by ring,
      energy_sq, frequencySq_ratio_heavy]
    change _ = (ratio r * polyN (ratio r) ^ 2 -
      256 * polyH (ratio r) ^ 3 * polyB (ratio r) ^ 6) / _
    simp only [div_pow, div_div_eq_mul_div]
    field_simp [hh.ne', hb.ne', hr.ne']
    ring
  have positive := heavyCurvaturePolynomial_pos (ratio r) (ratio_lower r) upper
  apply (sq_lt_sq₀ (by norm_num) (curvature_heavy_pos r).le).1
  have : 0 < curvature true r ^ 2 - (1 / 6 : ℝ) ^ 2 := by
    rw [difference]
    exact div_pos positive (by positivity)
  linarith

private theorem heavy_ratio_cut (r : ℝ) (hr : 0 ≤ r) (velocityBound : velocity true r < 11 / 20) :
    ratio r ≤ 2 := by
  let critical := Real.sqrt (85 / 16 : ℝ)
  have hc_nonneg : 0 ≤ critical := Real.sqrt_nonneg _
  have hc_sq : critical ^ 2 = (85 : ℝ) / 16 := Real.sq_sqrt (by norm_num)
  have hc_offset : offset critical = 9 / 2 := by rw [offset, hc_sq]; norm_num
  have hc_gap : gap critical = 15 / 2 := by
    rw [gap, hc_offset]
    convert Real.sqrt_sq (show 0 ≤ (15 / 2 : ℝ) by norm_num) using 1
    norm_num
  have hc_ratio : ratio critical = 2 := by rw [ratio, hc_offset, hc_gap]; norm_num
  have hc_gradient : gradient true critical = 13 / 20 := by
    norm_num [gradient, sign, hc_offset, hc_gap]
  have hc_freq : frequencySq true critical = 53 / 8 := by
    norm_num [frequencySq, hc_offset, hc_gap]
  have hc_speed_sq : velocity true critical ^ 2 = 2873 / 8480 := by
    rw [velocity, div_pow, mul_pow, hc_sq, hc_gradient, energy_sq, hc_freq]
    norm_num
  have hc_speed_pos : 0 ≤ velocity true critical := by
    unfold velocity
    exact div_nonneg (mul_nonneg hc_nonneg (gradient_pos true critical).le) (energy_pos true critical).le
  have hc_speed : 11 / 20 < velocity true critical := by
    apply (sq_lt_sq₀ (by norm_num) hc_speed_pos).1
    rw [hc_speed_sq]
    norm_num
  have radius_lt : r < critical :=
    velocity_heavy_strictMono.lt_iff_lt.1 (velocityBound.trans hc_speed)
  have offset_lt : offset r < offset critical := by
    unfold offset
    exact sub_lt_sub_right ((sq_lt_sq₀ hr hc_nonneg).2 radius_lt) _
  by_contra! h
  have inverse_lt : 1 / ratio r < (1 / 2 : ℝ) := (div_lt_iff₀ (ratio_pos r)).2 (by linarith)
  have formula := offset_ratio r
  linarith only [offset_lt, hc_offset, h, inverse_lt, formula]

private theorem curvature_light_negative_at_fixture :
    curvature false (Real.sqrt (85 / 16)) < 0 := by
  let radius := Real.sqrt (85 / 16 : ℝ)
  have hr : radius ^ 2 = (85 : ℝ) / 16 := Real.sq_sqrt (by norm_num)
  have ht : offset radius = 9 / 2 := by rw [offset, hr]; norm_num
  have hd : gap radius = 15 / 2 := by
    rw [gap, ht]
    convert Real.sqrt_sq (show 0 ≤ (15 / 2 : ℝ) by norm_num) using 1
    norm_num
  change curvature false radius < 0
  unfold curvature
  apply div_neg_of_neg_of_pos _ (pow_pos (energy_pos false radius) 3)
  norm_num [gradient, gradientSlope, sign, frequencySq, ht, hd, hr]

private theorem second_derivative_eq (heavy : Bool) (r : ℝ) :
    deriv (deriv (energy heavy)) r = curvature heavy r := by
  have derivative_eq : deriv (energy heavy) = velocity heavy := by
    funext x
    exact (hasDerivAt_energy heavy x).deriv
  rw [derivative_eq]
  exact (hasDerivAt_velocity heavy r).deriv

/-- The second radial derivative of the energy for the heavy (true) or light (false) mode. -/
def radialCurvature (heavy : Bool) (r : ℝ) : ℝ := deriv (deriv (energy heavy)) r

private theorem curvature_at_zero_pos (heavy : Bool) : 0 < radialCurvature heavy 0 := by
  unfold radialCurvature
  rw [second_derivative_eq]
  simpa [curvature] using div_pos
    (mul_pos (gradient_pos heavy 0) (frequencySq_pos heavy 0))
    (pow_pos (energy_pos heavy 0) 3)

/-- In the fixed two-species matter pencil, the light branch has positive
radial curvature at rest and strictly negative
radial curvature at one positive radius, yet every stationary heavy–light split
with nonnegative heavy momentum has positive total radial curvature. -/
theorem stationary_split_nondegenerate :
    0 < radialCurvature false 0 ∧ radialCurvature false (Real.sqrt (85 / 16)) < 0 ∧
      ∀ p q : ℝ, 0 ≤ p → deriv (energy true) p = deriv (energy false) q →
        0 < radialCurvature true p + radialCurvature false q := by
  refine ⟨curvature_at_zero_pos false, ?_, ?_⟩
  · rw [radialCurvature, second_derivative_eq]
    exact curvature_light_negative_at_fixture
  · intro p q hp stationary
    rw [(hasDerivAt_energy true p).deriv, (hasDerivAt_energy false q).deriv] at stationary
    unfold radialCurvature
    rw [second_derivative_eq, second_derivative_eq]
    have heavyBound : velocity true p < 11 / 20 := stationary ▸ velocity_light_lt q
    have hc := curvature_heavy_lower p (heavy_ratio_cut p hp heavyBound)
    have lc := curvature_light_gt q
    linarith

end
end D5.S3.Geometry.Lorentz.MovingMatterThreshold
