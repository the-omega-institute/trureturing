/- GID: D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/ClosedThreeBoostWigner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed rotation and inverse fibers for a closed path of three planar boosts. -/

import D5.S3.Geometry.Lorentz.TwoBoostRapidityBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Full rapidities are used. The return leg is the inverse of the positive left
polar factor of the forward product. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner
open Real TwoBoostWigner TwoBoostRapidityBudget

private def target (r φ : ℝ) : ℂ := ⟨r * cos φ, r * sin φ⟩

private theorem target_sq (r φ : ℝ) :
    (target r φ).re ^ 2 + (target r φ).im ^ 2 = r ^ 2 := by
  change (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2
  linear_combination r ^ 2 * sin_sq_add_cos_sq φ

private theorem phase_iff {a b θ r φ : ℝ} (hr : 0 < r) (hφ : |φ| < π / 2) :
    phasePoint a b θ = target r φ ↔ radius a b θ = r ∧ halfAngle a b θ = φ := by
  have hnorm : ‖target r φ‖ = r := by
    rw [Complex.norm_def, Complex.normSq_apply]
    rw [show (target r φ).re * (target r φ).re + (target r φ).im * (target r φ).im = r ^ 2 by
      simpa only [pow_two] using target_sq r φ, sqrt_sq hr.le]
  have harg : (target r φ).arg = φ := by
    have he : target r φ = (r : ℂ) * ((↑(cos φ) : ℂ) + ↑(sin φ) * Complex.I) := by
      apply Complex.ext <;> simp [target, Complex.mul_re, Complex.mul_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [he, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I (θ := φ) hr
      ⟨by linarith [(abs_lt.mp hφ).1, pi_pos], by linarith [(abs_lt.mp hφ).2, pi_pos]⟩
  rw [Complex.ext_norm_arg_iff, hnorm, harg]
  rfl

private theorem phase_principal (a b θ : ℝ) : |halfAngle a b θ| < π / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := polar a b θ
  exact h

private theorem circle_disk {C r φ : ℝ} (hr : 1 ≤ r) (hC : 1 ≤ C) :
    let z := target r φ
    (1 ≤ z.re ∧ z.re ≤ C ∧ z.im ^ 2 ≤ (z.re - 1) * (C - z.re)) ↔
      r ≤ C ∧ r ^ 2 + C ≤ (C + 1) * (r * cos φ) := by
  dsimp only
  let z := target r φ
  have hs := target_sq r φ
  have hpos : 0 < C + 1 := by linarith
  change (1 ≤ z.re ∧ z.re ≤ C ∧ z.im ^ 2 ≤ (z.re - 1) * (C - z.re)) ↔
    r ≤ C ∧ r ^ 2 + C ≤ (C + 1) * z.re
  constructor
  · rintro ⟨_, hupper, hdisk⟩
    have h : r ^ 2 + C ≤ (C + 1) * z.re := by nlinarith only [hs, hdisk]
    have hsq : r ^ 2 ≤ C ^ 2 := by
      nlinarith only [h, mul_le_mul_of_nonneg_left hupper hpos.le]
    exact ⟨le_of_not_gt fun hlt => (not_lt_of_ge hsq)
      (sq_lt_sq' (by linarith) hlt), h⟩
  · rintro ⟨hrC, h⟩
    have hx : z.re ≤ r := by
      change r * cos φ ≤ r
      simpa using mul_le_mul_of_nonneg_left (cos_le_one φ) (zero_le_one.trans hr)
    have hlow : 1 ≤ z.re := by
      apply (le_of_mul_le_mul_left ?_ hpos)
      nlinarith only [h, sq_nonneg (r - 1), hr]
    exact ⟨hlow, hx.trans hrC, by nlinarith only [hs, h]⟩

/-- The inverse positive left polar boost leaves the signed spin-plane rotation. -/
theorem return_rotation (a b θ : ℝ) :
    let Q := residual a b θ
    Q.PosDef ∧ Q.det = 1 ∧ Q.trace = 2 * radius a b θ ∧
      |halfAngle a b θ| < π / 2 ∧
      Q⁻¹ * product a b θ = rotation (halfAngle a b θ) := by
  obtain ⟨_, _, _, _, _, _, _, _, hφ, _, _, _, _, hM, hQ, hdet, htr, _⟩ := polar a b θ
  refine ⟨hQ, hdet, htr, hφ, ?_⟩
  have hunit : IsUnit (residual a b θ).det := hdet.symm ▸ isUnit_one
  rw [hM]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ hunit

/-- The exact fixed-budget, fixed-return image of the principal signed half-angle. -/
theorem signed_slice (P c φ : ℝ) :
    let C := cosh ((P - c) / 2)
    let r := cosh (c / 2)
    (∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = P ∧
      radius a b θ = r ∧ halfAngle a b θ = φ) ↔
    0 ≤ c ∧ 2 * c ≤ P ∧ |φ| < π / 2 ∧ r ^ 2 + C ≤ (C + 1) * (r * cos φ) := by
  dsimp only
  let C := cosh ((P - c) / 2)
  let r := cosh (c / 2)
  have hr : 0 < r := cosh_pos _
  have hcosh (hc : 0 ≤ c) (hs : 0 ≤ P - c) : r ≤ C ↔ 2 * c ≤ P := by
    rw [cosh_strictMonoOn.le_iff_le (show c / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; positivity)
      (show (P - c) / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; positivity)]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨a, b, θ, ha, hb, hc, hsum, hrad, hang⟩
    have hs : 0 ≤ P - c := by linarith
    have hφ := hang ▸ phase_principal a b θ
    have hpoint := (phase_iff hr hφ).mpr ⟨hrad, hang⟩
    have hdisk := (phase_disk hs (target r φ)).1.mp ⟨a, b, θ, ha, hb, by linarith, hpoint⟩
    obtain ⟨hrC, h⟩ := (circle_disk (one_le_cosh (c / 2)) (one_le_cosh ((P - c) / 2))).mp hdisk
    exact ⟨hc, (hcosh hc hs).mp hrC, hφ, h⟩
  · rintro ⟨hc, hbudget, hφ, h⟩
    have hs : 0 ≤ P - c := by linarith
    have hdisk := (circle_disk (one_le_cosh (c / 2)) (one_le_cosh ((P - c) / 2))).mpr
      ⟨(hcosh hc hs).mpr hbudget, h⟩
    obtain ⟨a, b, θ, ha, hb, hsum, hpoint⟩ := (phase_disk hs (target r φ)).1.mpr hdisk
    exact ⟨a, b, θ, ha, hb, hc, by linarith, (phase_iff hr hφ).mp hpoint⟩

/-- The same slice in full physical angle, with no separate principal-angle hypothesis. -/
theorem signed_slice_interval (P c Ω : ℝ) :
    let C := cosh ((P - c) / 2)
    let r := cosh (c / 2)
    (∃ a b θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = P ∧
      radius a b θ = r ∧ 2 * halfAngle a b θ = Ω) ↔
    0 ≤ c ∧ 2 * c ≤ P ∧ |Ω| ≤ 2 * arccos ((r ^ 2 + C) / ((C + 1) * r)) := by
  dsimp only
  let C := cosh ((P - c) / 2)
  let r := cosh (c / 2)
  let q := (r ^ 2 + C) / ((C + 1) * r)
  have hC : 1 ≤ C := one_le_cosh _
  have hr : 1 ≤ r := one_le_cosh _
  have hd : 0 < (C + 1) * r := mul_pos (by linarith) (by linarith)
  have hq : 0 < q := div_pos (by nlinarith [sq_nonneg r]) hd
  have hmax : arccos q < π / 2 := arccos_lt_pi_div_two.mpr hq
  have hqle (hc : 0 ≤ c) (hb : 2 * c ≤ P) : q ≤ 1 := by
    have hrC : r ≤ C := cosh_strictMonoOn.monotoneOn
      (show c / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; linarith)
      (show (P - c) / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; linarith) (by linarith)
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hrC)]
  have hangle (hφ : |Ω / 2| < π / 2) (hc : 0 ≤ c) (hb : 2 * c ≤ P) :
      q ≤ cos (Ω / 2) ↔ |Ω| ≤ 2 * arccos q := by
    calc
      q ≤ cos (Ω / 2) ↔ cos (arccos q) ≤ cos |Ω / 2| := by
        rw [cos_abs, cos_arccos (by linarith : -1 ≤ q) (hqle hc hb)]
      _ ↔ |Ω / 2| ≤ arccos q :=
        strictAntiOn_cos.le_iff_ge ⟨arccos_nonneg _, arccos_le_pi _⟩
          ⟨abs_nonneg _, by linarith [pi_pos]⟩
      _ ↔ |Ω| ≤ 2 * arccos q := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        constructor <;> intro ht <;> linarith
  have hle : q ≤ cos (Ω / 2) ↔ r ^ 2 + C ≤ (C + 1) * (r * cos (Ω / 2)) := by
    rw [div_le_iff₀ hd, mul_comm (cos (Ω / 2)), mul_assoc]
  have hconvert : ∀ t : ℝ, 2 * t = Ω ↔ t = Ω / 2 := by
    intro t
    constructor <;> intro h <;> linarith
  simp_rw [hconvert]
  have hslice := signed_slice P c (Ω / 2)
  dsimp only at hslice
  rw [hslice]
  constructor
  · rintro ⟨hc, hb, hφ, h⟩
    exact ⟨hc, hb, (hangle hφ hc hb).mp (hle.mpr h)⟩
  · rintro ⟨hc, hb, h⟩
    have hφ : |Ω / 2| < π / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact ⟨hc, hb, hφ, hle.mp ((hangle hφ hc hb).mpr h)⟩

/-- In a strict slice the split and the sine and cosine of the forward direction
characterize the full fiber. -/
theorem inverse_slice {P c φ a b θ : ℝ} (hc : 0 ≤ c) (hbudget : 2 * c < P)
    (hφ : |φ| < π / 2) (hsum : a + b + c = P)
    (hfeasible : cosh (c / 2) ^ 2 + cosh ((P - c) / 2) ≤
      (cosh ((P - c) / 2) + 1) * (cosh (c / 2) * cos φ)) :
    let s := P - c
    let C := cosh (s / 2)
    let r := cosh (c / 2)
    let x := r * cos φ
    let y := r * sin φ
    let D := x - y ^ 2 / (C - x)
    let d := 2 * arcosh D
    let A := (C + D) / 2
    let B := (C - D) / 2
    0 < B ∧
      ((radius a b θ = r ∧ halfAngle a b θ = φ) ↔
        ((a = (s + d) / 2 ∧ b = (s - d) / 2) ∨
          (b = (s + d) / 2 ∧ a = (s - d) / 2)) ∧
        cos θ = (x - A) / B ∧ sin θ = y / B) := by
  dsimp only
  let s := P - c
  let C := cosh (s / 2)
  let r := cosh (c / 2)
  let z := target r φ
  let D := z.re - z.im ^ 2 / (C - z.re)
  let d := 2 * arcosh D
  let A := (C + D) / 2
  let B := (C - D) / 2
  have hr : 0 < r := cosh_pos _
  have hrC : r < C := cosh_strictMonoOn
    (show c / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; linarith)
    (show s / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; dsimp [s]; linarith) (by dsimp [s]; linarith)
  obtain ⟨hx, _, hy⟩ := (circle_disk (one_le_cosh (c / 2)) (one_le_cosh (s / 2))).mpr
    ⟨hrC.le, hfeasible⟩
  have hlt : z.re < C := lt_of_le_of_lt
    (show r * cos φ ≤ r from by simpa using mul_le_mul_of_nonneg_left (cos_le_one φ) hr.le) hrC
  have hgap : 0 < C - z.re := sub_pos.mpr hlt
  have hD : 1 ≤ D := by
    dsimp [D]
    linarith [(div_le_iff₀ hgap).mpr hy]
  have hB : 0 < B := by
    dsimp [B, D]
    linarith [div_nonneg (sq_nonneg z.im) hgap.le]
  have hs : a + b = s := by dsimp [s]; linarith
  have hsplit := inverse_split hs hx hlt hy
  change ((∃ t, phasePoint a b t = z) ↔
    (a = (s + d) / 2 ∧ b = (s - d) / 2) ∨ (b = (s + d) / 2 ∧ a = (s - d) / 2)) at hsplit
  have coefficients (h : (a = (s + d) / 2 ∧ b = (s - d) / 2) ∨
      (b = (s + d) / 2 ∧ a = (s - d) / 2)) : center a b = A ∧ amplitude a b = B := by
    have hplus := (center_add_amplitude a b).trans (congrArg (fun u => cosh (u / 2)) hs)
    have hminus : center a b - amplitude a b = D := by
      rw [center_sub_amplitude]
      rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · rw [ha, hb, show (((s + d) / 2) - ((s - d) / 2)) / 2 = arcosh D by dsimp [d]; ring,
          cosh_arcosh hD]
      · rw [ha, hb, show (((s - d) / 2) - ((s + d) / 2)) / 2 = -arcosh D by dsimp [d]; ring,
          cosh_neg, cosh_arcosh hD]
    exact ⟨by dsimp [A]; linarith, by dsimp [B]; linarith⟩
  change 0 < B ∧ ((radius a b θ = r ∧ halfAngle a b θ = φ) ↔
    ((a = (s + d) / 2 ∧ b = (s - d) / 2) ∨
      (b = (s + d) / 2 ∧ a = (s - d) / 2)) ∧
    cos θ = (z.re - A) / B ∧ sin θ = z.im / B)
  refine ⟨hB, ?_⟩
  rw [← phase_iff hr hφ]
  constructor
  · intro h
    have hab := hsplit.mp ⟨θ, h⟩
    obtain ⟨hA, hB'⟩ := coefficients hab
    have hx' := congrArg Complex.re h
    have hy' := congrArg Complex.im h
    change center a b + amplitude a b * cos θ = z.re at hx'
    change amplitude a b * sin θ = z.im at hy'
    rw [hA, hB'] at hx'
    rw [hB'] at hy'
    exact ⟨hab, (eq_div_iff hB.ne').mpr (by linarith only [hx']),
      (eq_div_iff hB.ne').mpr (by linarith only [hy'])⟩
  · rintro ⟨hab, hcos, hsin⟩
    obtain ⟨hA, hB'⟩ := coefficients hab
    change cos θ = (z.re - A) / B at hcos
    change sin θ = z.im / B at hsin
    have hc' := (eq_div_iff hB.ne').mp hcos
    have hs' := (eq_div_iff hB.ne').mp hsin
    apply Complex.ext
    · change center a b + amplitude a b * cos θ = z.re
      rw [hA, hB']
      linarith only [hc']
    · change amplitude a b * sin θ = z.im
      rw [hB']
      linarith only [hs']

/-- At the right tip only the zero signed angle is possible. All nonnegative
splits are allowed, with alignment required exactly when both inputs are nonzero. -/
theorem right_tip_slice {P c φ a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbudget : 2 * c = P)
    (hsum : a + b + c = P) :
    (radius a b θ = cosh (c / 2) ∧ halfAngle a b θ = φ) ↔
      φ = 0 ∧ (a = 0 ∨ b = 0 ∨ cos θ = 1) := by
  have hsum' : a + b = c := by linarith
  have hr := cosh_pos (c / 2)
  have hp : |(0 : ℝ)| < π / 2 := by simpa using half_pos pi_pos
  have htip : target (cosh (c / 2)) 0 = ((cosh ((a + b) / 2) : ℝ) : ℂ) := by
    rw [hsum']
    apply Complex.ext
    · simp only [target, cos_zero, mul_one, Complex.ofReal_re]
    · simp only [target, sin_zero, mul_zero, Complex.ofReal_im]
  have hzero (hrad : radius a b θ = cosh (c / 2)) : halfAngle a b θ = 0 := by
    have hφ := phase_principal a b θ
    have he := (phase_iff hr hφ).mpr ⟨hrad, rfl⟩
    have hdisk := (phase_disk (add_nonneg ha hb) _).1.mp
      ⟨a, b, θ, ha, hb, rfl, he⟩
    rw [hsum'] at hdisk
    have h := ((circle_disk (one_le_cosh (c / 2)) (one_le_cosh (c / 2))).mp hdisk).2
    have hpos : 0 < (cosh (c / 2) + 1) * cosh (c / 2) := by
      linarith [mul_pos (show 0 < cosh (c / 2) + 1 by linarith) hr]
    have hle : 1 ≤ cos (halfAngle a b θ) := by
      apply le_of_mul_le_mul_left _ hpos
      nlinarith only [h]
    have hcos := le_antisymm (cos_le_one _) hle
    rw [← cos_abs, ← cos_zero] at hcos
    have heq := strictAntiOn_cos.injOn
      (show |halfAngle a b θ| ∈ Set.Icc 0 π from ⟨abs_nonneg _, by linarith [pi_pos]⟩)
      (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩) hcos
    exact abs_eq_zero.mp heq
  constructor
  · rintro ⟨hrad, hφ⟩
    have hz := hzero hrad
    exact ⟨hφ.symm.trans hz, right_tip.mp (htip ▸ (phase_iff hr hp).mpr ⟨hrad, hz⟩)⟩
  · rintro ⟨rfl, h⟩
    exact (phase_iff hr hp).mp (htip.symm ▸ right_tip.mpr h)

private def sliceCos (C r : ℝ) : ℝ := (r ^ 2 + C) / ((C + 1) * r)

private theorem sliceCos_pos (u v : ℝ) : 0 < sliceCos (cosh v) (cosh u) := by
  unfold sliceCos
  positivity

-- The two sinh factors encode the distance from the equilateral split
-- and the total half-rapidity.
private theorem slice_deriv (T u : ℝ) :
    HasDerivAt (fun t => sliceCos (cosh (T - t)) (cosh t))
      (sinh u * sinh (u - (T - u) / 2) * sinh T /
        (2 * cosh u ^ 2 * cosh ((T - u) / 2) ^ 3)) u := by
  let v := T - u
  let r := cosh u
  let h := sinh u
  let m := cosh (v / 2)
  let n := sinh (v / 2)
  have hr : 0 < r := cosh_pos _
  have hm : 0 < m := cosh_pos _
  have hC : 0 < cosh v + 1 := by linarith [one_le_cosh v]
  have hf := hasDerivAt_cosh u
  have hg : HasDerivAt (fun t => cosh (T - t)) (-sinh v) u := by
    simpa [v, Function.comp_def] using (hasDerivAt_cosh (T - u)).comp u
      ((hasDerivAt_const u T).sub (hasDerivAt_id u))
  unfold sliceCos
  convert ((hf.pow 2).add hg).div ((hg.add_const 1).mul hf)
    (mul_ne_zero hC.ne' hr.ne') using 1
  change h * sinh (u - v / 2) * sinh T / (2 * r ^ 2 * m ^ 3) =
    ((2 * r ^ 1 * h + -sinh v) * ((cosh v + 1) * r) -
      (r ^ 2 + cosh v) * (-sinh v * r + (cosh v + 1) * h)) /
      (((cosh v + 1) * r) ^ 2)
  have hCv : cosh v = m ^ 2 + n ^ 2 := by
    rw [show v = 2 * (v / 2) by ring, cosh_two_mul]
  have hSv : sinh v = 2 * n * m := by
    rw [show v = 2 * (v / 2) by ring, sinh_two_mul]
  have hmn : m ^ 2 - n ^ 2 = 1 := cosh_sq_sub_sinh_sq _
  have hrh : r ^ 2 - h ^ 2 = 1 := cosh_sq_sub_sinh_sq _
  have hCm : cosh v + 1 = 2 * m ^ 2 := by linarith only [hCv, hmn]
  have hmul : m * (r ^ 2 - cosh v) + r * h * n =
      (h * m - r * n) * (h * cosh v + r * sinh v) := by
    rw [hCv, hSv]
    linear_combination m * (m ^ 2 + n ^ 2) * hrh -
      (m * r ^ 2 + r * h * n) * hmn
  have hraw :
      ((2 * r ^ 1 * h + -sinh v) * ((cosh v + 1) * r) -
        (r ^ 2 + cosh v) * (-sinh v * r + (cosh v + 1) * h)) =
      2 * m * h * (m * (r ^ 2 - cosh v) + r * h * n) := by
    linear_combination h * (r ^ 2 - cosh v) * hCm +
      r * (r ^ 2 - 1) * hSv + 2 * n * m * r * hrh
  rw [hraw, hmul, hCm, sinh_sub, show T = u + v by dsimp [v]; ring, sinh_add]
  change h * (h * m - r * n) * (h * cosh v + r * sinh v) / (2 * r ^ 2 * m ^ 3) = _
  field_simp

private theorem slice_minimum {T u : ℝ} (hu : 0 ≤ u) (hT : 2 * u ≤ T) :
    let f := fun t => sliceCos (cosh (T - t)) (cosh t)
    f (T / 3) ≤ f u ∧ (f u = f (T / 3) ↔ u = T / 3) := by
  dsimp only
  let f := fun t => sliceCos (cosh (T - t)) (cosh t)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (slice_deriv T t).continuousAt
  have hanti : StrictAntiOn f (Set.Icc 0 (T / 3)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(slice_deriv T t).deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sinh_pos_iff.mpr ht.1)
          (sinh_neg_iff.mpr (by linarith [ht.2])))
        (sinh_pos_iff.mpr (by linarith [ht.1, ht.2]))) (by positivity)
  have hmono : StrictMonoOn f (Set.Icc (T / 3) (T / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
    intro t ht
    rw [interior_Icc] at ht
    rw [(slice_deriv T t).deriv]
    exact div_pos (mul_pos
      (mul_pos (sinh_pos_iff.mpr (by linarith [ht.1]))
        (sinh_pos_iff.mpr (by linarith [ht.1])))
      (sinh_pos_iff.mpr (by linarith [ht.1, ht.2]))) (by positivity)
  have hstrict (hne : u ≠ T / 3) : f (T / 3) < f u := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hanti ⟨hu, h.le⟩ ⟨by linarith, le_rfl⟩ h
    · exact hmono ⟨le_rfl, by linarith⟩ ⟨h.le, by linarith⟩ h
  exact ⟨by by_cases he : u = T / 3 <;> [simp [he]; exact (hstrict he).le],
    ⟨fun he => by_contra fun hne => (hstrict hne).ne he.symm, fun he => by rw [he]⟩⟩

private theorem equilateral_cos (P : ℝ) :
    sliceCos (cosh ((P - P / 3) / 2)) (cosh (P / 3 / 2)) =
      (3 * cosh (P / 6) ^ 2 - 1) / (2 * cosh (P / 6) ^ 3) := by
  rw [show (P - P / 3) / 2 = 2 * (P / 6) by ring,
    show P / 3 / 2 = P / 6 by ring, cosh_two_mul]
  have h : sinh (P / 6) ^ 2 = cosh (P / 6) ^ 2 - 1 := by
    linarith only [cosh_sq_sub_sinh_sq (P / 6)]
  rw [h]
  unfold sliceCos
  ring_nf

private theorem compare_cos {P c : ℝ} (hc : 0 ≤ c) (hb : 2 * c ≤ P) :
    let C := cosh ((P - c) / 2)
    let r := cosh (c / 2)
    let R := cosh (P / 6)
    (3 * R ^ 2 - 1) / (2 * R ^ 3) ≤ sliceCos C r ∧
      (sliceCos C r = (3 * R ^ 2 - 1) / (2 * R ^ 3) ↔ c = P / 3) := by
  have h := slice_minimum (T := P / 2) (u := c / 2) (by linarith) (by linarith)
  dsimp only at h ⊢
  rw [show P / 2 - c / 2 = (P - c) / 2 by ring,
    show P / 2 - P / 2 / 3 = (P - P / 3) / 2 by ring,
    show P / 2 / 3 = P / 3 / 2 by ring, equilateral_cos] at h
  exact ⟨h.1, h.2.trans ⟨fun e => by linarith, fun e => by linarith⟩⟩

/-- Every signed rotation in the sharp total-budget interval is realized
already with return rapidity one third of the total budget. -/
theorem total_interval (P Ω : ℝ) :
    let R := cosh (P / 6)
    (∃ a b c θ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = P ∧
      radius a b θ = cosh (c / 2) ∧ 2 * halfAngle a b θ = Ω) ↔
      0 ≤ P ∧ |Ω| ≤ 2 * arccos ((3 * R ^ 2 - 1) / (2 * R ^ 3)) := by
  dsimp only
  constructor
  · rintro ⟨a, b, c, θ, ha, hb, hc, hsum, hr, hΩ⟩
    obtain ⟨_, hbud, h⟩ := (signed_slice_interval P c Ω).mp
      ⟨a, b, θ, ha, hb, hc, hsum, hr, hΩ⟩
    have hle := arccos_le_arccos (compare_cos hc hbud).1
    exact ⟨by linarith, h.trans (mul_le_mul_of_nonneg_left hle (by norm_num))⟩
  · rintro ⟨hP, hΩ⟩
    rw [← equilateral_cos] at hΩ
    obtain ⟨a, b, θ, ha, hb, hc, hsum, hr, h⟩ := (signed_slice_interval P (P / 3) Ω).mpr
      ⟨by linarith, by linarith, hΩ⟩
    exact ⟨a, b, P / 3, θ, ha, hb, hc, hsum, hr, h⟩

/-- Among closed paths, either signed endpoint occurs exactly for an
equilateral rapidity split, including the zero-budget case. -/
theorem endpoint_equality {P a b c θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = P) (hrad : radius a b θ = cosh (c / 2)) :
    let R := cosh (P / 6)
    |2 * halfAngle a b θ| = 2 * arccos ((3 * R ^ 2 - 1) / (2 * R ^ 3)) ↔
      a = P / 3 ∧ b = P / 3 ∧ c = P / 3 := by
  dsimp only
  let φ := halfAngle a b θ
  let C := cosh ((P - c) / 2)
  let r := cosh (c / 2)
  let q := sliceCos C r
  let q₀ := (3 * cosh (P / 6) ^ 2 - 1) / (2 * cosh (P / 6) ^ 3)
  have hP : 0 ≤ P := by linarith
  rcases hP.eq_or_lt with hP | hP
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    have hc' : c = 0 := by linarith
    have hφ : φ = 0 := ((right_tip_slice ha hb (by linarith) hsum).mp ⟨hrad, rfl⟩).1
    rw [show halfAngle a b θ = 0 from hφ, ← hP]
    norm_num [ha', hb', hc']
  have hφ := phase_principal a b θ
  obtain ⟨_, hbudget, _, hs⟩ := (signed_slice P c φ).mp
    ⟨a, b, θ, ha, hb, hc, hsum, hrad, rfl⟩
  change r ^ 2 + C ≤ (C + 1) * (r * cos φ) at hs
  have hden : 0 < (C + 1) * r := by dsimp [C, r]; positivity
  have hq : q ≤ cos φ := (div_le_iff₀ hden).mpr (by rwa [mul_comm (cos φ), mul_assoc])
  have hmin := compare_cos hc hbudget
  change q₀ ≤ q ∧ (q = q₀ ↔ c = P / 3) at hmin
  have hq₀pos : 0 < q₀ := by
    dsimp only [q₀]
    rw [← equilateral_cos]
    exact sliceCos_pos _ _
  have hq₀le : q₀ ≤ 1 := hmin.1.trans (hq.trans (cos_le_one _))
  have hcrit : |2 * φ| = 2 * arccos q₀ ↔ cos φ = q₀ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_right_inj' (by norm_num)]
    constructor
    · intro h
      rw [← cos_abs, h, cos_arccos (by linarith) hq₀le]
    · intro h
      apply (arccos_eq_of_eq_cos (abs_nonneg φ) (by linarith [pi_pos]) _).symm
      simpa only [cos_abs] using h.symm
  have hsplit (hc' : c = P / 3) : cos φ = q ↔ a = b := by
    have hlt : 2 * c < P := by linarith
    let x := r * cos φ
    let y := r * sin φ
    let D := x - y ^ 2 / (C - x)
    have hx : x < C := lt_of_le_of_lt
      (by dsimp [x]; simpa using mul_le_mul_of_nonneg_left (cos_le_one φ) (cosh_pos _).le)
      (cosh_strictMonoOn (show c / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; linarith)
        (show (P - c) / 2 ∈ Set.Ici 0 by rw [Set.mem_Ici]; linarith) (by linarith))
    have hgap : 0 < C - x := sub_pos.mpr hx
    have hsq : x ^ 2 + y ^ 2 = r ^ 2 := target_sq r φ
    have hab := ((inverse_slice hc hlt hφ hsum hs).2.mp ⟨hrad, rfl⟩).1
    have hD : 1 ≤ D := by
      have hle : y ^ 2 ≤ (x - 1) * (C - x) := by
        change r ^ 2 + C ≤ (C + 1) * x at hs
        nlinarith only [hs, hsq]
      dsimp [D]
      linarith [(div_le_iff₀ hgap).mpr hle]
    have hD1 : cos φ = q ↔ D = 1 := by
      calc
        cos φ = q ↔ (C + 1) * x = r ^ 2 + C := by
          change cos φ = (r ^ 2 + C) / ((C + 1) * r) ↔ _
          rw [eq_div_iff hden.ne', mul_comm (cos φ), mul_assoc]
        _ ↔ y ^ 2 = (x - 1) * (C - x) := by
          constructor <;> intro h <;> nlinarith only [h, hsq]
        _ ↔ D = 1 := by
          rw [← div_eq_iff hgap.ne']
          dsimp only [D]
          constructor <;> intro h <;> linarith only [h]
    rw [hD1]
    change ((a = (P - c + 2 * arcosh D) / 2 ∧ b = (P - c - 2 * arcosh D) / 2) ∨
      (b = (P - c + 2 * arcosh D) / 2 ∧ a = (P - c - 2 * arcosh D) / 2)) at hab
    constructor
    · intro he
      rcases hab with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ <;>
        rw [he, arcosh_zero] at h₁ h₂ <;> linarith only [h₁, h₂]
    · intro he
      have hz : arcosh D = 0 := by
        rcases hab with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩ <;> linarith only [h₁, h₂, he]
      rw [← cosh_arcosh hD, hz, cosh_zero]
  rw [hcrit]
  constructor
  · intro h
    have he : q = q₀ := le_antisymm (h ▸ hq) hmin.1
    have hc' := hmin.2.mp he
    have hab := (hsplit hc').mp (h.trans he.symm)
    exact ⟨by linarith, by linarith, hc'⟩
  · rintro ⟨ha', hb', hc'⟩
    exact ((hsplit hc').mpr (ha'.trans hb'.symm)).trans (hmin.2.mpr hc')


/-- The sharp endpoint also has the quarter-angle hyperbolic tangent form. -/
theorem endpoint_arctan {P : ℝ} (hP : 0 ≤ P) :
    let R := cosh (P / 6)
    2 * arccos ((3 * R ^ 2 - 1) / (2 * R ^ 3)) =
      4 * arctan (√(tanh (P / 4) * tanh (P / 12) ^ 3)) := by
  dsimp only
  let x := P / 12
  let R := cosh (P / 6)
  let m := cosh x
  let n := sinh x
  let k := tanh (P / 4) * tanh x ^ 3
  have hm : 0 < m := cosh_pos _
  have hR : 1 ≤ R := one_le_cosh _
  have hRpos : 0 < R := cosh_pos _
  have hmn : m ^ 2 - n ^ 2 = 1 := cosh_sq_sub_sinh_sq x
  have hR' : R = 2 * m ^ 2 - 1 := by
    dsimp [R]
    rw [show P / 6 = 2 * x by dsimp [x]; ring, cosh_two_mul]
    dsimp [m, n] at *
    linarith only [hmn]
  have hR₁ : 0 < 2 * R - 1 := by linarith
  have hR₂ : 0 < R + 1 := by linarith
  have htriple :
      sinh (P / 4) = n * (2 * R + 1) ∧ cosh (P / 4) = m * (2 * R - 1) := by
    rw [show P / 4 = 2 * x + x by dsimp [x]; ring, sinh_add, cosh_add, sinh_two_mul,
      cosh_two_mul]
    change 2 * n * m * m + (m ^ 2 + n ^ 2) * n = n * (2 * R + 1) ∧
      (m ^ 2 + n ^ 2) * m + 2 * n * m * n = m * (2 * R - 1)
    rw [hR']
    constructor
    · linear_combination -n * hmn
    · linear_combination -3 * m * hmn
  have hk : k = ((R - 1) / (R + 1)) ^ 2 * ((2 * R + 1) / (2 * R - 1)) := by
    have htan : (n / m) ^ 2 = (R - 1) / (R + 1) := by
      rw [div_pow]
      apply (div_eq_div_iff (pow_ne_zero _ hm.ne') hR₂.ne').mpr
      rw [hR']
      linear_combination -2 * m ^ 2 * hmn
    dsimp only [k]
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, htriple.1, htriple.2]
    change n * (2 * R + 1) / (m * (2 * R - 1)) * (n / m) ^ 3 = _
    rw [← htan]
    field_simp [hm.ne', hR₁.ne']
  have hk₀ : 0 ≤ k := by
    have ht (t : ℝ) (ht : 0 ≤ t) : 0 ≤ tanh t := by
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (sinh_nonneg_iff.mpr ht) (cosh_pos t).le
    exact mul_nonneg (ht _ (by positivity)) (pow_nonneg (ht _ (by dsimp [x]; positivity)) _)
  have hcos : (3 * R ^ 2 - 1) / (2 * R ^ 3) = cos (2 * arctan (√k)) := by
    rw [cos_two_mul, cos_arctan, div_pow, one_pow, sq_sqrt (by positivity),
      sq_sqrt hk₀]
    have hk₁ : 0 < 1 + k := by linarith
    have hcross : (3 * R ^ 2 - 1) * (1 + k) = 2 * R ^ 3 * (1 - k) := by
      have hden : (R + 1) ^ 2 * (2 * R - 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hR₂.ne') hR₁.ne'
      have he : k * ((R + 1) ^ 2 * (2 * R - 1)) = (R - 1) ^ 2 * (2 * R + 1) := by
        rw [hk, div_pow, div_mul_div_comm, div_mul_cancel₀ _ hden]
      apply mul_right_cancel₀ hden
      linear_combination (3 * R ^ 2 - 1 + 2 * R ^ 3) * he
    apply (div_eq_iff (show (2 * R ^ 3) ≠ 0 by positivity)).mpr
    apply (mul_left_cancel₀ hk₁.ne')
    field_simp
    nlinarith only [hcross]
  have he := arccos_eq_of_eq_cos
    (mul_nonneg (by norm_num) (arctan_nonneg.mpr (sqrt_nonneg k)))
    (by linarith [arctan_lt_pi_div_two (√k)]) hcos
  change 2 * arccos ((3 * R ^ 2 - 1) / (2 * R ^ 3)) = 4 * arctan (√k)
  linarith

end D5.S3.Geometry.Lorentz.ClosedThreeBoostWigner
