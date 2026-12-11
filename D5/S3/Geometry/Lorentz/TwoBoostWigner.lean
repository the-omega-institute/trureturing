/- GID: D5/S3/Geometry/Lorentz/TwoBoostWigner
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/TwoBoostWigner
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Active Pauli polar factorization and signed inverse classification for two planar boosts. -/

import D5.S3.Geometry.Lorentz.SL2CLorentzCover4D
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Full rapidities are used throughout. The ordered spatial plane is (Z, X). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Real
open scoped Matrix

namespace D5.S3.Geometry.Lorentz.TwoBoostWigner

open OmegaMath.SU2EulerCover (rotY boostZ coe_rotY coe_boostZ)
open SL2CLorentzCover4D (lorentzOfSL2C lorentzVec lorentzOfSL2C_rotY lorentzOfSL2C_boostZ
  lorentzOfSL2C_mul pauliHerm minkowski_from_pauliHerm)

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- The real spin-plane rotation by the half-angle. -/
def rotation (t : ℝ) : M₂ := !![cos t, -sin t; sin t, cos t]

/-- A positive diagonal real spin boost of full rapidity `t`. -/
def axialBoost (t : ℝ) : M₂ := !![exp (t / 2), 0; 0, exp (-(t / 2))]

/-- The real spin boost tilted from +Z towards +X by `θ`. -/
def tiltedBoost (b θ : ℝ) : M₂ := rotation (θ / 2) * axialBoost b * rotation (-(θ / 2))

/-- The first boost is axial and the second is tilted. -/
def product (a b θ : ℝ) : M₂ := tiltedBoost b θ * axialBoost a

/-- Center of the half-angle circle. -/
def center (a b : ℝ) : ℝ := cosh (a / 2) * cosh (b / 2)

/-- Radius of the half-angle circle for nonnegative rapidities. -/
def amplitude (a b : ℝ) : ℝ := sinh (a / 2) * sinh (b / 2)

/-- Half-trace and half-skew placed in the complex plane. -/
def phasePoint (a b θ : ℝ) : ℂ := ⟨center a b + amplitude a b * cos θ, amplitude a b * sin θ⟩

/-- The radial coordinate of the phase point. -/
def radius (a b θ : ℝ) : ℝ := ‖phasePoint a b θ‖

/-- The signed half-angle in the active ordered plane (Z, X). -/
def halfAngle (a b θ : ℝ) : ℝ := (phasePoint a b θ).arg

/-- The positive factor of the real spin product. -/
def residual (a b θ : ℝ) : M₂ := product a b θ * rotation (-halfAngle a b θ)

/-- The same product in the frozen active spinor cover. -/
def spinProduct (a b θ : ℝ) : SL2CLorentzCover4D.SL2C :=
  rotY θ * boostZ b * rotY (-θ) * boostZ a

/-- Subtracting the signed amplitude from the center gives the cosh of the half-difference. -/
theorem center_sub_amplitude (a b : ℝ) :
    center a b - amplitude a b = cosh ((a - b) / 2) := by
  rw [show (a - b) / 2 = a / 2 - b / 2 by ring, cosh_sub]
  rfl

/-- Adding the signed amplitude to the center gives the cosh of the half-sum. -/
theorem center_add_amplitude (a b : ℝ) :
    center a b + amplitude a b = cosh ((a + b) / 2) := by
  rw [show (a + b) / 2 = a / 2 + b / 2 by ring, cosh_add]
  rfl

private theorem real_part_lower (a b θ : ℝ) :
    center a b - |amplitude a b| = min (cosh ((a - b) / 2)) (cosh ((a + b) / 2)) ∧
    1 ≤ center a b - |amplitude a b| ∧
    center a b - |amplitude a b| ≤ (phasePoint a b θ).re := by
  have hmin : center a b - |amplitude a b| =
      min (cosh ((a - b) / 2)) (cosh ((a + b) / 2)) := by
    rw [← center_sub_amplitude, ← center_add_amplitude]
    rcases le_total 0 (amplitude a b) with h | h
    · rw [abs_of_nonneg h, min_eq_left (by linarith)]
    · rw [abs_of_nonpos h, sub_neg_eq_add, min_eq_right (by linarith)]
  refine ⟨hmin, by rw [hmin]; exact le_min (one_le_cosh _) (one_le_cosh _), ?_⟩
  have hcos : |amplitude a b * cos θ| ≤ |amplitude a b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos θ, cos_le_one θ⟩)
  change center a b - |amplitude a b| ≤ center a b + amplitude a b * cos θ
  linarith [neg_abs_le (amplitude a b * cos θ)]

private theorem real_part_pos (a b θ : ℝ) :
    0 < (phasePoint a b θ).re := by
  obtain ⟨_, h₁, h₂⟩ := real_part_lower a b θ
  linarith

private theorem phase_coefficients {z : ℂ} (hx : 0 < z.re) :
    0 < ‖z‖ ∧ |z.arg| < π / 2 ∧
      ‖z‖ * cos z.arg = z.re ∧ ‖z‖ * sin z.arg = z.im := by
  have hz : z ≠ 0 := by
    intro h
    simp [h] at hx
  have hn := norm_pos_iff.mpr hz
  exact ⟨hn, Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx),
    by rw [Complex.cos_arg hz]; field_simp,
    by rw [Complex.sin_arg]; field_simp⟩

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem rotation_det (t : ℝ) : (rotation t).det = 1 := by
  rw [rotation, Matrix.det_fin_two_of]
  nlinarith [sin_sq_add_cos_sq t]

private theorem rotation_transpose (t : ℝ) : (rotation t)ᵀ = rotation (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

private theorem rotation_cancel (t : ℝ) : rotation (-t) * rotation t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [sin_sq_add_cos_sq t]

private theorem axialBoost_det (a : ℝ) : (axialBoost a).det = 1 := by
  rw [axialBoost, Matrix.det_fin_two_of]
  simp [← exp_add]

private theorem axialBoost_transpose (a : ℝ) : (axialBoost a)ᵀ = axialBoost a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem product_det (a b θ : ℝ) : (product a b θ).det = 1 := by
  simp [product, tiltedBoost, Matrix.det_mul, rotation_det, axialBoost_det]

private theorem product_half_trace_skew (a b θ : ℝ) :
    (product a b θ).trace / 2 = (phasePoint a b θ).re ∧
    (product a b θ 1 0 - product a b θ 0 1) / 2 = (phasePoint a b θ).im := by
  have hcos : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by
    simpa only [show 2 * (θ / 2) = θ by ring] using cos_two_mul' (θ / 2)
  have hsin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    simpa only [show 2 * (θ / 2) = θ by ring] using sin_two_mul (θ / 2)
  have hn := sin_sq_add_cos_sq (θ / 2)
  constructor
  · simp [product, tiltedBoost, rotation, axialBoost, Matrix.trace_fin_two,
      phasePoint, center, amplitude, hcos, cosh_eq, sinh_eq]
    linear_combination
      (((exp (a / 2) + exp (-(a / 2))) * (exp (b / 2) + exp (-(b / 2)))) / 4) * hn
  · simp [product, tiltedBoost, rotation, axialBoost, Matrix.mul_apply, Fin.sum_univ_two,
      phasePoint, amplitude, hsin, sinh_eq]
    ring

private theorem posDef_of_symm_det_trace {P : M₂} (hs : Pᵀ = P)
    (hd : P.det = 1) (ht : 0 < P.trace) : P.PosDef := by
  have hoff : P 1 0 = P 0 1 := congr_fun (congr_fun hs 0) 1
  rw [Matrix.det_fin_two, hoff] at hd
  rw [Matrix.trace_fin_two] at ht
  have h00 : 0 < P 0 0 := by
    by_contra! h
    have hp : 0 ≤ P 1 1 := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hp, sq_nonneg (P 0 1)]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs, ?_⟩
  intro v hv
  have hsq : 0 < (P 0 0 * v 0 + P 0 1 * v 1) ^ 2 + (v 1) ^ 2 := by
    by_contra! h
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (P 0 0 * v 0 + P 0 1 * v 1)]
    have hv0 : v 0 = 0 := by
      have hzero : P 0 0 * v 0 = 0 := by
        rw [hv1, mul_zero, add_zero] at h
        nlinarith
      exact (mul_eq_zero.mp hzero).resolve_left h00.ne'
    apply hv
    funext i
    fin_cases i
    · exact hv0
    · exact hv1
  apply pos_of_mul_pos_left _ h00.le
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial, hoff]
  calc
    _ = (P 0 0 * v 0 + P 0 1 * v 1) ^ 2 + (v 1) ^ 2 := by
      linear_combination (v 1) ^ 2 * hd
    _ > 0 := hsq

private theorem spinProduct_coe (a b θ : ℝ) :
    (spinProduct a b θ : SL2CLorentzCover4D.H2) = (product a b θ).map Complex.ofReal := by
  change (rotY θ : SL2CLorentzCover4D.H2) * (boostZ b : SL2CLorentzCover4D.H2) *
    (rotY (-θ) : SL2CLorentzCover4D.H2) * (boostZ a : SL2CLorentzCover4D.H2) = _
  have hrot (t : ℝ) : (rotY t : SL2CLorentzCover4D.H2) =
      (rotation (t / 2)).map Complex.ofRealHom := by
    rw [coe_rotY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hboost (t : ℝ) : (boostZ t : SL2CLorentzCover4D.H2) =
      (axialBoost t).map Complex.ofRealHom := by
    rw [coe_boostZ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axialBoost, neg_div, -Complex.ofReal_exp]
  change _ = (product a b θ).map Complex.ofRealHom
  simp only [product, tiltedBoost, Matrix.map_mul, ← neg_div, ← hrot, ← hboost]

private theorem time_time (a b θ : ℝ) :
    lorentzOfSL2C (spinProduct a b θ) 0 0 = (product a b θ * (product a b θ)ᵀ).trace / 2 := by
  have hrest : pauliHerm (Pi.single 0 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliHerm, Pi.single_apply, Matrix.one_apply]
  change lorentzVec (spinProduct a b θ) (Pi.single 0 1) 0 = _
  rw [lorentzVec, hrest, Matrix.mul_one, spinProduct_coe]
  simp [minkowski_from_pauliHerm, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, Complex.add_re, Complex.mul_re]

private theorem trace_gram (a b θ : ℝ) :
    (product a b θ * (product a b θ)ᵀ).trace / 2 = 2 * radius a b θ ^ 2 - 1 := by
  obtain ⟨hx, hy⟩ := product_half_trace_skew a b θ
  have hd := product_det a b θ
  rw [Matrix.det_fin_two] at hd
  rw [radius, norm_sq, ← hx, ← hy]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  linear_combination -hd

private theorem radius_sq (a b θ : ℝ) :
    radius a b θ ^ 2 = center a b ^ 2 + amplitude a b ^ 2 +
      2 * center a b * amplitude a b * cos θ := by
  rw [radius, norm_sq]
  change (center a b + amplitude a b * cos θ) ^ 2 + (amplitude a b * sin θ) ^ 2 = _
  linear_combination amplitude a b ^ 2 * sin_sq_add_cos_sq θ

private theorem calibrated_forward (a b θ : ℝ) :
    2 * radius a b θ ^ 2 - 1 = cosh a * cosh b + sinh a * sinh b * cos θ := by
  rw [radius_sq]
  conv_rhs =>
    rw [show a = 2 * (a / 2) by ring, show b = 2 * (b / 2) by ring,
      cosh_two_mul, cosh_two_mul, sinh_two_mul, sinh_two_mul]
  dsimp [center, amplitude]
  linear_combination (cosh (b / 2) ^ 2 - sinh (b / 2) ^ 2) *
    cosh_sq_sub_sinh_sq (a / 2) + cosh_sq_sub_sinh_sq (b / 2)

private theorem axialBoost_posDef (a : ℝ) : (axialBoost a).PosDef := by
  apply posDef_of_symm_det_trace (axialBoost_transpose a) (axialBoost_det a)
  rw [axialBoost, Matrix.trace_fin_two_of]
  exact add_pos (exp_pos _) (exp_pos _)

private theorem tiltedBoost_posDef (b θ : ℝ) : (tiltedBoost b θ).PosDef := by
  have h : (rotation (-(θ / 2)))ᴴ = rotation (θ / 2) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, rotation_transpose, neg_neg]
  rw [tiltedBoost, ← h]
  apply (axialBoost_posDef b).conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit _)
  rw [Matrix.isUnit_iff_isUnit_det, rotation_det]
  exact isUnit_one

private theorem symmetric_rotation_readout {Q : M₂} (hQ : Qᵀ = Q) (ψ : ℝ) :
    let N := Q * rotation ψ
    N.trace / 2 = Q.trace / 2 * cos ψ ∧
      (N 1 0 - N 0 1) / 2 = Q.trace / 2 * sin ψ := by
  have hoff : Q 1 0 = Q 0 1 := congr_fun (congr_fun hQ 0) 1
  constructor <;> simp [rotation, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hoff] <;> ring

/-- Real polar factors, their active orientation, and the time of the image of rest. -/
theorem polar (a b θ : ℝ) :
    let M := product a b θ
    let P := residual a b θ
    let ρ := radius a b θ
    let φ := halfAngle a b θ
    let x := (phasePoint a b θ).re
    let y := (phasePoint a b θ).im
    M.det = 1 ∧ M.trace / 2 = x ∧ (M 1 0 - M 0 1) / 2 = y ∧
    center a b - |amplitude a b| = min (cosh ((a - b) / 2)) (cosh ((a + b) / 2)) ∧
    1 ≤ center a b - |amplitude a b| ∧ center a b - |amplitude a b| ≤ x ∧
    ρ = √(x ^ 2 + y ^ 2) ∧ 0 < ρ ∧ |φ| < π / 2 ∧
    cos φ = x / ρ ∧ sin φ = y / ρ ∧
    (rotation φ)ᵀ * rotation φ = 1 ∧ (rotation φ).det = 1 ∧
    M = P * rotation φ ∧ P.PosDef ∧ P.det = 1 ∧ P.trace = 2 * ρ ∧
    (spinProduct a b θ : SL2CLorentzCover4D.H2) = M.map Complex.ofReal ∧
    (rotY (2 * φ) : SL2CLorentzCover4D.H2) = (rotation φ).map Complex.ofReal ∧
    lorentzOfSL2C (rotY (2 * φ)) =
      !![1, 0, 0, 0; 0, cos (2 * φ), 0, sin (2 * φ);
         0, 0, 1, 0; 0, -sin (2 * φ), 0, cos (2 * φ)] ∧
    lorentzOfSL2C (spinProduct a b θ) 0 0 = (M * Mᵀ).trace / 2 ∧
    (M * Mᵀ).trace / 2 = 2 * ρ ^ 2 - 1 ∧
    2 * ρ ^ 2 - 1 = cosh a * cosh b + sinh a * sinh b * cos θ ∧
    (axialBoost a).PosDef ∧ (axialBoost a).det = 1 ∧
    (tiltedBoost b θ).PosDef ∧ (tiltedBoost b θ).det = 1 ∧
    (∀ i, lorentzOfSL2C (spinProduct a b θ) i 2 = if i = 2 then 1 else 0) ∧
    (∀ (Q : M₂) (ψ : ℝ), Q.PosDef → |ψ| < π / 2 →
      M = Q * rotation ψ → Q = P ∧ ψ = φ) := by
  dsimp only
  obtain ⟨hx, hy⟩ := product_half_trace_skew a b θ
  obtain ⟨hmin, hl, hu⟩ := real_part_lower a b θ
  obtain ⟨hr, hp, hc, hs⟩ := phase_coefficients (real_part_pos a b θ)
  let φ := halfAngle a b θ
  let ρ := radius a b θ
  let M := product a b θ
  let P := residual a b θ
  change 0 < ρ at hr
  change |φ| < π / 2 at hp
  change ρ * cos φ = _ at hc
  change ρ * sin φ = _ at hs
  have hnorm : ρ = √((phasePoint a b θ).re ^ 2 + (phasePoint a b θ).im ^ 2) := by
    rw [← norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rfl
  have hsym : Pᵀ = P := by
    have hoff : P 1 0 = P 0 1 := by
      simp only [P, residual, rotation, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        cos_neg, sin_neg]
      change M 1 0 * cos φ + M 1 1 * -sin φ = M 0 0 * - -sin φ + M 0 1 * cos φ
      rw [show M 1 0 = M 0 1 + 2 * (ρ * sin φ) by rw [hs]; linarith [hy]]
      have hdiag : M 1 1 = 2 * (ρ * cos φ) - M 0 0 := by
        rw [hc]; rw [Matrix.trace_fin_two] at hx; linarith
      rw [hdiag]
      ring
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hoff
    · exact hoff.symm
    · rfl
  have hd : P.det = 1 := by simp [P, residual, Matrix.det_mul, product_det, rotation_det]
  have ht : P.trace = 2 * ρ := by
    rw [Matrix.trace_fin_two] at hx
    simp [P, residual, rotation, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    change M 0 0 * cos φ - M 0 1 * sin φ +
      (M 1 0 * sin φ + M 1 1 * cos φ) = 2 * ρ
    linear_combination ρ * (sin_sq_add_cos_sq φ) * 2 - 2 * cos φ * (hc - hx) -
      2 * sin φ * (hs - hy)
  refine ⟨product_det a b θ, hx, hy, hmin, hl, hu, hnorm, hr, hp,
    (eq_div_iff hr.ne').mpr (by linarith only [hc]), (eq_div_iff hr.ne').mpr (by linarith only [hs]),
    ?_, rotation_det φ, ?_, posDef_of_symm_det_trace hsym hd (by linarith), hd, ht,
    spinProduct_coe a b θ, ?_, lorentzOfSL2C_rotY _, time_time a b θ, trace_gram a b θ,
    calibrated_forward a b θ, axialBoost_posDef a, axialBoost_det a, tiltedBoost_posDef b θ,
    by simp [tiltedBoost, Matrix.det_mul, rotation_det, axialBoost_det], ?_, ?_⟩
  · rw [rotation_transpose, rotation_cancel]
  · simp [residual, Matrix.mul_assoc, rotation_cancel]
  · rw [coe_rotY, show 2 * φ / 2 = φ by ring]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotation, φ]


  · intro i
    rw [spinProduct, lorentzOfSL2C_mul, lorentzOfSL2C_mul, lorentzOfSL2C_mul,
      lorentzOfSL2C_rotY, lorentzOfSL2C_rotY, lorentzOfSL2C_boostZ, lorentzOfSL2C_boostZ]
    fin_cases i <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  · intro Q ψ hQ hpψ hN
    change M = Q * rotation ψ at hN
    have hsymQ : Qᵀ = Q := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
    obtain ⟨hcQ, hsQ⟩ := symmetric_rotation_readout hsymQ ψ
    change M.trace / 2 = _ at hx
    change (M 1 0 - M 0 1) / 2 = _ at hy
    rw [hN, hcQ] at hx
    rw [hN, hsQ] at hy
    have hnormQ := norm_sq (phasePoint a b θ)
    rw [← hx, ← hy] at hnormQ
    have htQ : 0 < Q.trace / 2 := by linarith [hQ.trace_pos]
    have he : Q.trace / 2 = ρ := by
      change ρ ^ 2 = _ at hnormQ
      have hsum : (Q.trace / 2 * cos ψ) ^ 2 + (Q.trace / 2 * sin ψ) ^ 2 =
          (Q.trace / 2) ^ 2 := by
        linear_combination (Q.trace / 2) ^ 2 * sin_sq_add_cos_sq ψ
      rw [hsum] at hnormQ
      nlinarith
    rw [he] at hy
    have hψ : ψ = φ := strictMonoOn_sin.injOn
      ⟨(abs_lt.mp hpψ).1.le, (abs_lt.mp hpψ).2.le⟩
      ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩
      (mul_left_cancel₀ hr.ne' (hy.trans hs.symm))
    refine ⟨?_, hψ⟩
    rw [hψ] at hN
    change Q = M * rotation (-φ)
    rw [hN, Matrix.mul_assoc, show rotation φ * rotation (-φ) = 1 by
      simpa using rotation_cancel (-φ), Matrix.mul_one]

/-- Reversal transposes the real product, negates the rotation, and conjugates the
positive factor. The nonnegative rapidity is calibrated by the frozen axial boost. -/
theorem reversal_and_rapidity (a b θ : ℝ) :
    let M := product a b θ
    let P := residual a b θ
    let φ := halfAngle a b θ
    let ρ := radius a b θ
    let Q := rotation (-φ) * P * rotation φ
    let G := lorentzOfSL2C (spinProduct a b θ) 0 0
    Mᵀ = axialBoost a * tiltedBoost b θ ∧ Mᵀ = Q * rotation (-φ) ∧
    Q.PosDef ∧ Q.det = 1 ∧ Q.trace = P.trace ∧
    (Mᵀ * M).trace = (M * Mᵀ).trace ∧
    lorentzOfSL2C (rotY (-2 * φ)) =
      !![1, 0, 0, 0; 0, cos (-2 * φ), 0, sin (-2 * φ);
        0, 0, 1, 0; 0, -sin (-2 * φ), 0, cos (-2 * φ)] ∧
    ∃! γ : ℝ, 0 ≤ γ ∧ cosh (γ / 2) = ρ ∧
      G = cosh γ ∧ G = lorentzOfSL2C (boostZ γ) 0 0 := by
  dsimp only
  let M := product a b θ
  let P := residual a b θ
  let φ := halfAngle a b θ
  let ρ := radius a b θ
  obtain ⟨_, _, _, _, hl, hu, _, _, _, _, _, _, _, hM, hP, hdet, htr,
    _, _, _, htime, hgram, _, _, _, _, _, _, _⟩ := polar a b θ
  change M = P * rotation φ at hM
  change P.PosDef at hP
  have hsym : Pᵀ = P := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian
  have hcancel : rotation φ * rotation (-φ) = 1 := by
    simpa using rotation_cancel (-φ)
  have htilt : (tiltedBoost b θ)ᵀ = tiltedBoost b θ := by
    simp [tiltedBoost, Matrix.transpose_mul, axialBoost_transpose, rotation_transpose,
      Matrix.mul_assoc]
  have hρ : 1 ≤ ρ := hl.trans (hu.trans (Complex.re_le_norm _))
  refine ⟨by rw [product, Matrix.transpose_mul, axialBoost_transpose, htilt],
    ?_, ?_, by simp [Matrix.det_mul, rotation_det, hdet], ?_, Matrix.trace_mul_comm _ _,
    lorentzOfSL2C_rotY _, ?_⟩
  · calc
      Mᵀ = rotation (-φ) * P := by rw [hM, Matrix.transpose_mul, hsym, rotation_transpose]
      _ = _ := by
        change _ = (rotation (-φ) * P * rotation φ) * rotation (-φ)
        simp [Matrix.mul_assoc, hcancel]
  · have hrot : (rotation φ).conjTranspose = rotation (-φ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, rotation_transpose]
    change (rotation (-φ) * P * rotation φ).PosDef
    rw [← hrot]
    apply hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit _)
    rw [Matrix.isUnit_iff_isUnit_det, rotation_det]
    exact isUnit_one
  · rw [Matrix.trace_mul_comm (rotation (-φ) * P), ← Matrix.mul_assoc, hcancel, Matrix.one_mul]
  · refine ⟨2 * arcosh ρ, ?_, ?_⟩
    · have hγ : cosh (2 * arcosh ρ / 2) = ρ := by
        rw [show 2 * arcosh ρ / 2 = arcosh ρ by ring, cosh_arcosh hρ]
      refine ⟨by linarith [arcosh_nonneg hρ], hγ, ?_, ?_⟩
      · rw [htime, hgram, cosh_two_mul, cosh_arcosh hρ]
        nlinarith [cosh_sq_sub_sinh_sq (arcosh ρ), cosh_arcosh hρ]
      · rw [lorentzOfSL2C_boostZ, htime, hgram, cosh_two_mul, cosh_arcosh hρ]
        change 2 * ρ ^ 2 - 1 = ρ ^ 2 + sinh (arcosh ρ) ^ 2
        have h := cosh_sq_sub_sinh_sq (arcosh ρ)
        rw [cosh_arcosh hρ] at h
        linarith
    · intro γ h
      have hhalf := cosh_injOn (show γ / 2 ∈ Set.Ici 0 by change 0 ≤ γ / 2; linarith [h.1])
        (arcosh_nonneg hρ) (h.2.1.trans (cosh_arcosh hρ).symm)
      linarith

private theorem direction_exists {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ θ : ℝ, θ ∈ Set.Ioc (-π) π ∧ cos θ = u ∧ sin θ = v := by
  let z : ℂ := ⟨u, v⟩
  have hn : ‖z‖ = 1 := by
    have he := norm_sq z
    change ‖z‖ ^ 2 = u ^ 2 + v ^ 2 at he
    rw [h] at he
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := by
    intro hz
    simp [hz] at hn
  exact ⟨z.arg, Complex.arg_mem_Ioc z, by rw [Complex.cos_arg hz, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

private theorem realizes (a b θ ρ φ : ℝ) (hr : 0 < ρ) (hp : |φ| < π / 2) :
    radius a b θ = ρ ∧ halfAngle a b θ = φ ↔
      ρ * cos φ = center a b + amplitude a b * cos θ ∧
      ρ * sin φ = amplitude a b * sin θ := by
  obtain ⟨hr₀, hp₀, hc, hs⟩ := phase_coefficients (real_part_pos a b θ)
  change 0 < radius a b θ at hr₀
  change |halfAngle a b θ| < π / 2 at hp₀
  change radius a b θ * cos (halfAngle a b θ) = _ at hc
  change radius a b θ * sin (halfAngle a b θ) = _ at hs
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨hc, hs⟩
  · rintro ⟨hc', hs'⟩
    have hsq := norm_sq (phasePoint a b θ)
    change radius a b θ ^ 2 = (center a b + amplitude a b * cos θ) ^ 2 +
      (amplitude a b * sin θ) ^ 2 at hsq
    rw [← hc', ← hs'] at hsq
    have heq : radius a b θ = ρ := by
      nlinarith [show (ρ * cos φ) ^ 2 + (ρ * sin φ) ^ 2 = ρ ^ 2 by
        linear_combination ρ ^ 2 * sin_sq_add_cos_sq φ]
    refine ⟨heq, strictMonoOn_sin.injOn ?_ ?_ ?_⟩
    · exact ⟨(abs_lt.mp hp₀).1.le, (abs_lt.mp hp₀).2.le⟩
    · exact ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩
    · apply mul_left_cancel₀ hr.ne'
      rw [← heq] at hs'
      exact (heq ▸ hs).trans (heq ▸ hs').symm

private theorem of_circle (a b ρ φ : ℝ)
    (hB : amplitude a b ≠ 0) (hr : 0 < ρ) (hp : |φ| < π / 2)
    (h : (ρ * cos φ - center a b) ^ 2 + (ρ * sin φ) ^ 2 = amplitude a b ^ 2) :
    ∃ θ, radius a b θ = ρ ∧ halfAngle a b θ = φ := by
  obtain ⟨θ, _, hc, hs⟩ := direction_exists
    (u := (ρ * cos φ - center a b) / amplitude a b)
    (v := ρ * sin φ / amplitude a b) (by field_simp; nlinarith)
  apply Exists.intro θ
  apply (realizes a b θ ρ φ hr hp).mpr
  rw [eq_div_iff hB] at hc hs
  exact ⟨by linarith, by linarith⟩

/-- The full circle criterion. At zero amplitude every direction gives the singleton.
At nonzero amplitude each point gives one relative direction modulo a full turn. -/
theorem joint_image (a b ρ φ : ℝ) :
    let onCircle := 0 < ρ ∧ |φ| < π / 2 ∧
      (ρ * cos φ - center a b) ^ 2 + (ρ * sin φ) ^ 2 = amplitude a b ^ 2
    ((∃ θ, radius a b θ = ρ ∧ halfAngle a b θ = φ) ↔ onCircle) ∧
    (amplitude a b = 0 → ∀ θ,
      (radius a b θ = ρ ∧ halfAngle a b θ = φ) ↔ ρ = center a b ∧ φ = 0) ∧
    (amplitude a b ≠ 0 → onCircle →
      ∃ t : ℝ, t ∈ Set.Ioc (-π) π ∧
        cos t = (ρ * cos φ - center a b) / amplitude a b ∧
        sin t = ρ * sin φ / amplitude a b ∧
        ∀ θ, (radius a b θ = ρ ∧ halfAngle a b θ = φ) ↔
          ∃ n : ℤ, θ = t + n * (2 * π)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨θ, hρ, hφ⟩
      have ⟨hr, hp, _, _⟩ := phase_coefficients (real_part_pos a b θ)
      change 0 < radius a b θ at hr
      change |halfAngle a b θ| < π / 2 at hp
      rw [hρ] at hr
      rw [hφ] at hp
      have ⟨hc, hs⟩ := (realizes a b θ ρ φ hr hp).mp ⟨hρ, hφ⟩
      refine ⟨hr, hp, ?_⟩
      rw [hc, hs]
      linear_combination amplitude a b ^ 2 * sin_sq_add_cos_sq θ
    · rintro ⟨hr, hp, h⟩
      by_cases hB : amplitude a b = 0
      · rw [hB, zero_pow (by decide : 2 ≠ 0)] at h
        have hc : ρ * cos φ - center a b = 0 := by
          nlinarith [sq_nonneg (ρ * sin φ)]
        have hs : ρ * sin φ = 0 := by
          nlinarith [sq_nonneg (ρ * cos φ - center a b)]
        exact ⟨0, (realizes a b 0 ρ φ hr hp).mpr
          (by simpa only [hB, zero_mul, add_zero] using And.intro (sub_eq_zero.mp hc) hs)⟩
      · exact of_circle a b ρ φ hB hr hp h
  · intro hB θ
    have hA : 0 < center a b := mul_pos (cosh_pos _) (cosh_pos _)
    have hpoint : phasePoint a b θ = (center a b : ℂ) := by
      apply Complex.ext <;> simp [phasePoint, hB]
    simp [radius, halfAngle, hpoint, abs_of_pos hA, Complex.arg_ofReal_of_nonneg hA.le,
      eq_comm]
  · rintro hB ⟨hr, hp, h⟩
    have coordinates (θ : ℝ) :
        (radius a b θ = ρ ∧ halfAngle a b θ = φ) ↔
          cos θ = (ρ * cos φ - center a b) / amplitude a b ∧
          sin θ = ρ * sin φ / amplitude a b := by
      rw [realizes a b θ ρ φ hr hp, eq_div_iff hB, eq_div_iff hB]
      constructor <;> rintro ⟨hc, hs⟩ <;> constructor <;> linarith
    obtain ⟨t, ht, hc, hs⟩ := direction_exists
      (u := (ρ * cos φ - center a b) / amplitude a b)
      (v := ρ * sin φ / amplitude a b) (by field_simp; nlinarith)
    refine ⟨t, ht, hc, hs, fun θ ↦ ?_⟩
    rw [coordinates θ, ← hc, ← hs]
    constructor
    · rintro ⟨hcos, hsin⟩
      have he : cos (θ - t) = 1 := by
        rw [cos_sub, hcos, hsin]
        nlinarith [sin_sq_add_cos_sq t]
      obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp he
      exact ⟨n, by linarith⟩
    · rintro ⟨n, rfl⟩
      exact ⟨cos_add_int_mul_two_pi t n, sin_add_int_mul_two_pi t n⟩

private theorem circle_quadratic (A B r φ : ℝ) :
    (r * cos φ - A) ^ 2 + (r * sin φ) ^ 2 = B ^ 2 ↔
      (r - A * cos φ) ^ 2 = B ^ 2 - (A * sin φ) ^ 2 := by
  constructor <;> intro h
  · linear_combination h + (A ^ 2 - r ^ 2) * sin_sq_add_cos_sq φ
  · linear_combination h - (A ^ 2 - r ^ 2) * sin_sq_add_cos_sq φ

private theorem admissible_bound {A B φ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hBA : B < A) (hp : |φ| < π / 2) :
    (0 ≤ B ^ 2 - (A * sin φ) ^ 2 ↔ |φ| ≤ arcsin (B / A)) ∧
    (B ^ 2 - (A * sin φ) ^ 2 = 0 ↔ |φ| = arcsin (B / A)) := by
  have ht : B / A ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos hB hA], (div_lt_one hA).mpr hBA |>.le⟩
  have hα : 0 ≤ arcsin (B / A) := arcsin_nonneg.mpr (div_nonneg hB.le hA.le)
  have hφ : |φ| ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [abs_nonneg φ, pi_pos], hp.le⟩
  have hα' : arcsin (B / A) ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  have hsin : sin |φ| = |sin φ| := by
    rcases le_total 0 φ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by
        linarith [(abs_lt.mp hp).2, pi_pos]))]
    · rw [abs_of_nonpos h, sin_neg, abs_of_nonpos]
      have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -φ by linarith) (show -φ ≤ π by
        linarith [(abs_lt.mp hp).1, pi_pos])
      rwa [sin_neg, neg_nonneg] at hs
  have hprod : 0 ≤ A * |sin φ| := mul_nonneg hA.le (abs_nonneg _)
  have he : (A * |sin φ|) ^ 2 = (A * sin φ) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
  constructor
  · rw [← (strictMonoOn_sin.le_iff_le hφ hα'), hsin, sin_arcsin' ht, le_div_iff₀ hA]
    constructor <;> intro h <;> nlinarith
  · rw [← (strictMonoOn_sin.injOn.eq_iff hφ hα'), hsin, sin_arcsin' ht, eq_div_iff hA.ne']
    constructor <;> intro h <;> nlinarith

/-- Every admissible signed angle has the two indicated positive radial roots.
The equality case is the tangent and the corresponding Lorentz threshold. -/
theorem signed_fibers (a b φ : ℝ) (hB : 0 < amplitude a b) :
    let A := center a b
    let B := amplitude a b
    let D := A ^ 2 - B ^ 2
    let α := arcsin (B / A)
    let d := √(B ^ 2 - (A * sin φ) ^ 2)
    let lo := A * cos φ - d
    let hi := A * cos φ + d
    ((∃ θ, halfAngle a b θ = φ) ↔ |φ| ≤ α) ∧
    (|φ| ≤ α →
      0 < lo ∧ 0 < hi ∧ lo * hi = D ∧
      (∀ r, (∃ θ, radius a b θ = r ∧ halfAngle a b θ = φ) ↔ r = lo ∨ r = hi) ∧
      (lo = hi ↔ |φ| = α) ∧
      (2 * lo ^ 2) * (2 * hi ^ 2) = (cosh a + cosh b) ^ 2) ∧
    (∀ θ, halfAngle a b θ = φ →
      (|φ| = α ↔ cos θ = -B / A) ∧
      (|φ| = α ↔ 2 * radius a b θ ^ 2 - 1 = cosh a + cosh b - 1)) := by
  dsimp only
  let A := center a b
  let B := amplitude a b
  let D := A ^ 2 - B ^ 2
  let α := arcsin (B / A)
  let d := √(B ^ 2 - (A * sin φ) ^ 2)
  let lo := A * cos φ - d
  let hi := A * cos φ + d
  change 0 < B at hB
  have hBA : B < A := by
    have h := center_sub_amplitude a b
    change A - B = _ at h
    linarith [one_le_cosh ((a - b) / 2)]
  have hA : 0 < A := hB.trans hBA
  have hD : 0 < D := by
    change 0 < A ^ 2 - B ^ 2
    nlinarith
  have hD' : 2 * D = cosh a + cosh b := by
    have ha' := cosh_sq_sub_sinh_sq (a / 2)
    have hb' := cosh_sq_sub_sinh_sq (b / 2)
    have ca := cosh_two_mul (a / 2)
    have cb := cosh_two_mul (b / 2)
    rw [show 2 * (a / 2) = a by ring] at ca
    rw [show 2 * (b / 2) = b by ring] at cb
    dsimp [D, A, B, center, amplitude]
    linear_combination (2 * cosh (b / 2) ^ 2) * ha' +
      (2 * sinh (a / 2) ^ 2) * hb' - ha' + hb' - ca - cb
  have hα : α < π / 2 := arcsin_lt_pi_div_two.mpr ((div_lt_one hA).mpr hBA)
  have data (h : |φ| ≤ α) :
      0 < lo ∧ 0 < hi ∧ lo * hi = D ∧
      (∀ r, (∃ θ, radius a b θ = r ∧ halfAngle a b θ = φ) ↔ r = lo ∨ r = hi) ∧
      (lo = hi ↔ |φ| = α) ∧
      (2 * lo ^ 2) * (2 * hi ^ 2) = (cosh a + cosh b) ^ 2 := by
    have hp : |φ| < π / 2 := h.trans_lt hα
    obtain ⟨hn, hz⟩ := admissible_bound hA hB hBA hp
    have hd : d ^ 2 = B ^ 2 - (A * sin φ) ^ 2 := sq_sqrt (hn.mpr h)
    have hd₀ : 0 ≤ d := sqrt_nonneg _
    have hc : 0 < A * cos φ := mul_pos hA (cos_pos_of_mem_Ioo (abs_lt.mp hp))
    have hmul : lo * hi = D := by
      dsimp [lo, hi, D]
      linear_combination -hd + A ^ 2 * sin_sq_add_cos_sq φ
    have hhi : 0 < hi := by dsimp [hi]; linarith
    have hlo : 0 < lo := pos_of_mul_pos_left (hmul ▸ hD) hhi.le
    refine ⟨hlo, hhi, hmul, ?_, ?_, ?_⟩
    · intro r
      constructor
      · intro hh
        obtain ⟨_, _, hcirc⟩ := (joint_image a b r φ).1.mp hh
        have hq := (circle_quadratic A B r φ).mp hcirc
        have hf : (r - lo) * (r - hi) = 0 := by
          dsimp [lo, hi]
          linear_combination hq - hd
        exact (mul_eq_zero.mp hf).imp sub_eq_zero.mp sub_eq_zero.mp
      · intro he
        have hr := he.elim (fun e ↦ e ▸ hlo) (fun e ↦ e ▸ hhi)
        apply of_circle a b r φ hB.ne' hr hp
        apply (circle_quadratic A B r φ).mpr
        rcases he with rfl | rfl <;> dsimp [lo, hi] <;> linear_combination hd
    · rw [← hz, ← hd, sq_eq_zero_iff]
      dsimp [lo, hi]
      constructor <;> intro h <;> linarith
    · rw [← hD', ← hmul]
      ring
  refine ⟨?_, data, ?_⟩
  · constructor
    · rintro ⟨θ, hθ⟩
      obtain ⟨_, hp, hcirc⟩ :=
        (joint_image a b (radius a b θ) φ).1.mp ⟨θ, rfl, hθ⟩
      apply (admissible_bound hA hB hBA hp).1.mp
      rw [← (circle_quadratic A B (radius a b θ) φ).mp hcirc]
      positivity
    · intro h
      obtain ⟨θ, _, hθ⟩ := ((data h).2.2.2.1 lo).mpr (Or.inl rfl)
      exact ⟨θ, hθ⟩
  · intro θ hθ
    let r := radius a b θ
    obtain ⟨hr, hp, hcirc⟩ :=
      (joint_image a b r φ).1.mp ⟨θ, rfl, hθ⟩
    have hq := (circle_quadratic A B r φ).mp hcirc
    have he : r ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * cos θ := radius_sq a b θ
    have htan : |φ| = α ↔ r = A * cos φ := by
      rw [← (admissible_bound hA hB hBA hp).2, ← hq, sq_eq_zero_iff, sub_eq_zero]
    have heq : r = A * cos φ ↔ r ^ 2 = D := by
      change _ ↔ r ^ 2 = A ^ 2 - B ^ 2
      have hlin : r ^ 2 + A ^ 2 - B ^ 2 = 2 * A * r * cos φ := by
        linear_combination hq - A ^ 2 * sin_sq_add_cos_sq φ
      constructor
      · intro h
        rw [show 2 * A * r * cos φ = 2 * r * (A * cos φ) by ring, ← h] at hlin
        linarith
      · intro h
        have hh : r * (r - A * cos φ) = 0 := by
          linear_combination (h + hlin) / 2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hr.ne')
    have hc' : cos θ = -B / A ↔ r ^ 2 = D := by
      rw [eq_div_iff hA.ne']
      dsimp [D]
      constructor
      · intro h
        linear_combination he + 2 * B * h
      · intro h
        apply (mul_left_cancel₀ (show 2 * B ≠ 0 by positivity))
        linear_combination h - he
    exact ⟨htan.trans (heq.trans hc'.symm), htan.trans (heq.trans
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)⟩


/-- The radial interval and the two signed angles for each radius, with the exact
collinear seam and its equal-rapidity endpoint. -/
theorem radial_fibers (a b : ℝ) (hB : 0 < amplitude a b) :
    let A := center a b
    let B := amplitude a b
    let β := fun r : ℝ ↦ arccos ((r ^ 2 + A ^ 2 - B ^ 2) / (2 * A * r))
    (∀ r, (∃ θ, radius a b θ = r) ↔ r ∈ Set.Icc (A - B) (A + B)) ∧
    (∀ r ∈ Set.Icc (A - B) (A + B),
      (∀ φ, (∃ θ, radius a b θ = r ∧ halfAngle a b θ = φ) ↔ φ = -β r ∨ φ = β r) ∧
      (β r = 0 ↔ r = A - B ∨ r = A + B)) ∧
    (∀ θ, (halfAngle a b θ = 0 ↔ cos θ = -1 ∨ cos θ = 1) ∧
      (radius a b θ = cosh ((a - b) / 2) ↔ cos θ = -1) ∧
      (radius a b θ = cosh ((a + b) / 2) ↔ cos θ = 1)) ∧
    2 * arcosh (radius a b 0) = |a + b| ∧
    2 * arcosh (radius a b π) = |a - b| ∧
    (a = b → radius a b π = 1 ∧ halfAngle a b π = 0) := by
  dsimp only
  let A := center a b
  let B := amplitude a b
  let β := fun r : ℝ ↦ arccos ((r ^ 2 + A ^ 2 - B ^ 2) / (2 * A * r))
  change 0 < B at hB
  have hminus : 1 ≤ A - B := by rw [center_sub_amplitude]; exact one_le_cosh _
  have hA : 0 < A := by linarith
  have hAB : 0 < 2 * A * B := by positivity
  have hsq (θ : ℝ) : radius a b θ ^ 2 = A ^ 2 + B ^ 2 + 2 * A * B * cos θ :=
    radius_sq a b θ
  have hrange (r : ℝ) : (∃ θ, radius a b θ = r) ↔ r ∈ Set.Icc (A - B) (A + B) := by
    constructor
    · rintro ⟨θ, rfl⟩
      have hpos := (phase_coefficients (real_part_pos a b θ)).1
      change 0 < radius a b θ at hpos
      exact ⟨by nlinarith [hsq θ, mul_nonneg hAB.le (show 0 ≤ cos θ + 1 by
                  linarith [neg_one_le_cos θ])],
             by nlinarith [hsq θ, mul_nonneg hAB.le (sub_nonneg.mpr (cos_le_one θ))]⟩
    · intro h
      have hr : 0 < r := by linarith [h.1]
      let c := (r ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)
      have hc₁ : -1 ≤ c := by dsimp [c]; apply (le_div_iff₀ hAB).2; nlinarith [h.1]
      have hc₂ : c ≤ 1 := by dsimp [c]; apply (div_le_iff₀ hAB).2; nlinarith [h.2]
      refine ⟨arccos c, ?_⟩
      have hs := hsq (arccos c)
      rw [cos_arccos hc₁ hc₂] at hs
      have he : 2 * A * B * c = r ^ 2 - A ^ 2 - B ^ 2 := by dsimp [c]; field_simp
      rw [he] at hs
      have hnon : 0 ≤ radius a b (arccos c) := norm_nonneg _
      nlinarith
  have endpoints (θ : ℝ) :
      (radius a b θ = A - B ↔ cos θ = -1) ∧ (radius a b θ = A + B ↔ cos θ = 1) := by
    have hr : 0 < radius a b θ := (phase_coefficients (real_part_pos a b θ)).1
    constructor <;> constructor <;> intro h
    · have he := hsq θ
      rw [h] at he
      apply (mul_left_cancel₀ hAB.ne')
      linear_combination -he
    · have he := hsq θ
      rw [h] at he
      nlinarith
    · have he := hsq θ
      rw [h] at he
      apply (mul_left_cancel₀ hAB.ne')
      linear_combination -he
    · have he := hsq θ
      rw [h] at he
      nlinarith
  have hzero (θ : ℝ) : halfAngle a b θ = 0 ↔ cos θ = -1 ∨ cos θ = 1 := by
    have ⟨hr, hp, _, hs⟩ := phase_coefficients (real_part_pos a b θ)
    change radius a b θ * sin (halfAngle a b θ) = B * sin θ at hs
    change |halfAngle a b θ| < π / 2 at hp
    rw [or_comm, ← sin_eq_zero_iff_cos_eq]
    constructor
    · intro h
      rw [h, sin_zero, mul_zero] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left hB.ne'
    · intro h
      rw [h, mul_zero] at hs
      have he := (mul_eq_zero.mp hs).resolve_left hr.ne'
      exact (strictMonoOn_sin.injOn ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (he.trans sin_zero.symm))
  refine ⟨hrange, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h
    have hr : 0 < r := by linarith [h.1]
    let q := (r ^ 2 + A ^ 2 - B ^ 2) / (2 * A * r)
    have hden : 0 < 2 * A * r := by positivity
    have hq : 0 < q := by
      apply div_pos _ hden
      nlinarith [sq_pos_of_pos hr]
    have hprod : (r - (A - B)) * (A + B - r) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)
    have hq₁ : q ≤ 1 := by dsimp [q]; apply (div_le_iff₀ hden).2; nlinarith
    have hβ : β r < π / 2 := arccos_lt_pi_div_two.mpr hq
    have hβ₀ : 0 ≤ β r := arccos_nonneg q
    have hbcos : cos (β r) = q := cos_arccos (by linarith) hq₁
    have eqcos (φ : ℝ) :
        (r * cos φ - A) ^ 2 + (r * sin φ) ^ 2 = B ^ 2 ↔ cos φ = q := by
      change _ ↔ cos φ = (r ^ 2 + A ^ 2 - B ^ 2) / (2 * A * r)
      rw [eq_div_iff hden.ne']
      constructor <;> intro he
      · linear_combination -he + r ^ 2 * sin_sq_add_cos_sq φ
      · linear_combination -he + r ^ 2 * sin_sq_add_cos_sq φ
    have hsqrange (φ : ℝ) (hp : |φ| < π / 2) (hc : cos φ = q) : |φ| = β r := by
      apply strictAntiOn_cos.injOn (show |φ| ∈ Set.Icc 0 π from
        ⟨abs_nonneg _, by linarith [pi_pos]⟩) (show β r ∈ Set.Icc 0 π from
        ⟨hβ₀, by linarith [pi_pos]⟩)
      rcases le_total 0 φ with hφ | hφ
      · rw [abs_of_nonneg hφ, hc, hbcos]
      · rw [abs_of_nonpos hφ, cos_neg, hc, hbcos]
    refine ⟨fun φ ↦ ?_, ?_⟩
    · constructor
      · intro he
        obtain ⟨_, hp, hc⟩ := (joint_image a b r φ).1.mp he
        have habs := hsqrange φ hp ((eqcos φ).mp hc)
        rcases le_total 0 φ with hφ | hφ
        · exact Or.inr (by rwa [abs_of_nonneg hφ] at habs)
        · exact Or.inl (by rw [abs_of_nonpos hφ] at habs; linarith)
      · rintro (rfl | rfl)
        · exact of_circle a b r _ hB.ne' hr (by rwa [abs_neg, abs_of_nonneg hβ₀])
            ((eqcos _).mpr (by rw [cos_neg, hbcos]))
        · exact of_circle a b r _ hB.ne' hr (by rwa [abs_of_nonneg hβ₀])
            ((eqcos _).mpr hbcos)
    · change arccos q = 0 ↔ _
      rw [arccos_eq_zero, ← (show q = 1 ↔ 1 ≤ q from
        ⟨fun e ↦ e ▸ le_rfl, fun hq₂ ↦ le_antisymm hq₁ hq₂⟩)]
      change (r ^ 2 + A ^ 2 - B ^ 2) / (2 * A * r) = 1 ↔ _
      rw [div_eq_iff hden.ne']
      constructor
      · intro he
        have hz : (r - (A - B)) * (r - (A + B)) = 0 := by linear_combination he
        exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp
      · rintro (rfl | rfl) <;> ring
  · intro θ
    simpa only [← center_sub_amplitude, ← center_add_amplitude] using
      ⟨hzero θ, endpoints θ⟩
  · have hr := (endpoints 0).2.mpr cos_zero
    change radius a b 0 = center a b + amplitude a b at hr
    rw [hr, center_add_amplitude, ← cosh_abs, arcosh_cosh (abs_nonneg _),
      abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  · have hr := (endpoints π).1.mpr cos_pi
    change radius a b π = center a b - amplitude a b at hr
    rw [hr, center_sub_amplitude, ← cosh_abs, arcosh_cosh (abs_nonneg _),
      abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    ring
  · intro hab
    have hc : cos π = -1 := cos_pi
    have hr := (endpoints π).1.mpr hc
    change radius a b π = center a b - amplitude a b at hr
    rw [center_sub_amplitude, show a - b = 0 by linarith, zero_div, cosh_zero] at hr
    exact ⟨hr, (hzero π).mpr (Or.inl hc)⟩

end D5.S3.Geometry.Lorentz.TwoBoostWigner
