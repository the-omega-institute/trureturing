/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The five-copy input-ray detection probability in the Bloch chart and at its pole. -/

import D5.S3.Quantum.PureState.CubeAntipodeFidelityPolynomial
import D5.S3.Quantum.PureState.CubeAntipodeOptimality

/-! The seven Kraus rows give the actual outcome probability for each pure input. -/

open Matrix
open scoped ComplexConjugate Matrix

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.PureState.CubeAntipodeFidelity

open CubeAntipodeInstruments.Five (kraus action dicke)
open CubeAntipodeOptimality (spinorProjector expect_pure pure_kraus)

private def radius (z : ℂ) : ℝ := 1 + Complex.normSq z
private def faceSquares (z : ℂ) (i : Fin 3) : ℝ :=
  (![2 * (z.re + z.im)^2, 2 * (z.re - z.im)^2, (1-Complex.normSq z)^2] : Fin 3 → ℝ) i /
    radius z ^ 2

private def normalizedQubit (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (↑(radius z) : ℂ)⁻¹ • spinorProjector ![1,z]

private def normalizedDicke (z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  (↑(radius z) : ℂ)⁻¹ ^ 5 • spinorProjector (dicke z)

private theorem radius_pos (z : ℂ) : 0 < radius z :=
  add_pos_of_pos_of_nonneg (by norm_num) (Complex.normSq_nonneg z)

private theorem pure_trace_overlap (z : ℂ) (v : Fin 2 → ℂ) :
    (spinorProjector ![1,z] * spinorProjector v).trace =
      (Complex.normSq (v 0 + conj z * v 1) : ℂ) := by
  rw [Matrix.trace_mul_comm]
  change (spinorProjector v * vecMulVec (![1,z] : Fin 2 → ℂ) (star ![1,z])).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact expect_pure z v

private theorem scaled_action (k : ℂ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    action (k • M) = k • action M := by
  unfold action
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- The actual input-ray detection probability of the five-copy channel in the spinor chart. -/
theorem fiveKraus_spinorChart_loss (z : ℂ) :
    ((normalizedQubit z * action (normalizedDicke z)).trace).re =
      infidelity (faceSquares z 0) (faceSquares z 1) (faceSquares z 2) := by
  rw [normalizedQubit, normalizedDicke, scaled_action, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul]
  have hsum : (spinorProjector ![1,z] * action (spinorProjector (dicke z))).trace =
      (↑(∑ r : Fin 7, Complex.normSq (((kraus r).mulVec (dicke z)) 0 +
        conj z * ((kraus r).mulVec (dicke z)) 1)) : ℂ) := by
    unfold action
    rw [Matrix.mul_sum, Matrix.trace_sum]
    push_cast
    simp only [pure_kraus, pure_trace_overlap]
  rw [hsum]
  let N := ∑ r : Fin 7, Complex.normSq (((kraus r).mulVec (dicke z)) 0 +
      conj z * ((kraus r).mulVec (dicke z)) 1)
  change ((↑(radius z) : ℂ)⁻¹ • ((↑(radius z) : ℂ)⁻¹ ^ 5 • (↑N : ℂ))).re = _
  simp only [smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  let a := 2*(z.re+z.im)^2
  let b := 2*(z.re-z.im)^2
  let c := (1-Complex.normSq z)^2
  let s := radius z
  have hf : 8 * N = 3*s^6 - 7*(a*b+b*c+c*a)*s^2 - 18*a*b*c :=
    fiveKraus_loss_numerator z
  change s⁻¹ * (s⁻¹^5 * N) =
    (3 - 7 * (a / s^2 * (b / s^2) + b / s^2 * (c / s^2) + c / s^2 * (a / s^2)) -
      18 * (a / s^2 * (b / s^2) * (c / s^2))) / 8
  field_simp [show s ≠ 0 from (radius_pos z).ne']
  linear_combination hf


open CubeAntipodeInstruments.Five

/-- The south pole has unit Dicke coordinate five and the loss at a face normal. -/
theorem fiveKraus_pole_loss :
    ((Matrix.single (1 : Fin 2) 1 (1:ℂ) *
      action (Matrix.single (5 : Fin 6) 5 (1:ℂ))).trace).re = infidelity 0 0 1 := by
  rw [Matrix.trace_single_mul, one_smul]
  unfold action
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h (r : Fin 7) :
      (∑ j : Fin 6, (∑ k : Fin 6, kraus r 1 k *
            Matrix.single (5 : Fin 6) 5 (1:ℂ) k j) * star (kraus r 1 j)) =
        kraus r 1 5 * star (kraus r 1 5) := by
    classical
    rw [Finset.sum_eq_single (5 : Fin 6)]
    · congr 1
      rw [Finset.sum_eq_single (5 : Fin 6)]
      · simp
      · intro b _ hb
        simp [Matrix.single, Ne.symm hb]
      · simp
    · intro b _ hb
      have hz : ∀ k, Matrix.single (5 : Fin 6) 5 (1:ℂ) k b = 0 := by
        intro k
        simp [Matrix.single, Ne.symm hb]
      simp [hz]
    · simp
  simp only [h]
  norm_num [Fin.sum_univ_succ, kraus, rows, a, b, za, zb, weight, Nat.choose,
    Matrix.of_apply, infidelity, Complex.star_def, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, Complex.mul_re]

/-- Every point of the face-normal unit sphere lies in the spinor chart or at its pole. -/
theorem bloch_faceSquares_covered (X Y Z : ℝ) (h : X^2+Y^2+Z^2=1) :
    (X = 0 ∧ Y = 0 ∧ Z = -1) ∨
    ∃ z : ℂ, faceSquares z 0 = X^2 ∧ faceSquares z 1 = Y^2 ∧ faceSquares z 2 = Z^2 := by
  by_cases hZ : Z = -1
  · left
    exact ⟨by nlinarith [sq_nonneg Y],by nlinarith [sq_nonneg X],hZ⟩
  right
  let t : ℝ := Real.sqrt 2
  let d : ℝ := 1 + Z
  have ht : t^2 = 2 := Real.sq_sqrt (by norm_num)
  have htN : t ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdN : d ≠ 0 := by intro hz; apply hZ; dsimp [d] at hz; linarith
  let z : ℂ := ⟨(X+Y)/(t*d),(X-Y)/(t*d)⟩
  have hnr : Complex.normSq z = (1-Z)/d := by
    change ((X+Y)/(t*d)) * ((X+Y)/(t*d)) + ((X-Y)/(t*d)) * ((X-Y)/(t*d)) = (1-Z)/d
    field_simp [htN,hdN]
    dsimp [d]
    linear_combination 2*h + (Z^2-1)*ht
  have hrad : radius z = 2/d := by
    unfold radius
    rw [hnr]
    field_simp [hdN]
    dsimp [d]
    ring
  refine ⟨z, ?_, ?_, ?_⟩
  · change 2*((X+Y)/(t*d)+(X-Y)/(t*d))^2 / radius z^2 = X^2
    rw [hrad]
    field_simp [htN,hdN]
    rw [ht]
    ring
  · change 2*((X+Y)/(t*d)-(X-Y)/(t*d))^2 / radius z^2 = Y^2
    rw [hrad]
    field_simp [htN,hdN]
    rw [ht]
    ring
  · change (1-Complex.normSq z)^2 / radius z^2 = Z^2
    rw [hnr,hrad]
    field_simp [hdN]
    dsimp [d]
    ring

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
