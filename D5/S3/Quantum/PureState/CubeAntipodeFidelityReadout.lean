/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout
   generality: G
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact five-copy antipode fidelity for every pure Bloch input. -/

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
private theorem fiveKraus_spinorChart_loss (z : ℂ) :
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
private theorem fiveKraus_pole_loss :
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

private def faceCoordinates (z : ℂ) : Fin 3 → ℝ :=
  ![Real.sqrt 2 * (z.re+z.im) / radius z, Real.sqrt 2 * (z.re-z.im) / radius z,
    (1 - Complex.normSq z) / radius z]

private theorem faceSquares_eq (z : ℂ) (i : Fin 3) :
    faceSquares z i = (faceCoordinates z i)^2 := by
  have ht : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · change 2 * (z.re+z.im)^2 / radius z^2 = ((Real.sqrt 2 * (z.re+z.im)) / radius z)^2
    rw [div_pow, mul_pow, ht]
  · change 2 * (z.re-z.im)^2 / radius z^2 = ((Real.sqrt 2 * (z.re-z.im)) / radius z)^2
    rw [div_pow, mul_pow, ht]
  · change (1-Complex.normSq z)^2 / radius z^2 = ((1-Complex.normSq z) / radius z)^2
    rw [div_pow]

/-- The signed Bloch coordinates of a pure five-copy input. The missing chart
point is the south pole. -/
def pureInputBloch : Option ℂ → Fin 3 → ℝ
  | none => ![0,0,-1]
  | some z => faceCoordinates z

/-- The projector onto the incoming pure qubit ray. -/
def pureInputRay : Option ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | none => Matrix.single 1 1 1
  | some z => normalizedQubit z

/-- The normalized five-fold preparation in Dicke coordinates. -/
def pureDickeState : Option ℂ → Matrix (Fin 6) (Fin 6) ℂ
  | none => Matrix.single 5 5 1
  | some z => normalizedDicke z

private theorem bloch_coordinates_covered (X Y Z : ℝ) (h : X^2+Y^2+Z^2=1) :
    (X = 0 ∧ Y = 0 ∧ Z = -1) ∨
    ∃ z : ℂ, faceCoordinates z 0 = X ∧ faceCoordinates z 1 = Y ∧ faceCoordinates z 2 = Z := by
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
  · change t*((X+Y)/(t*d)+(X-Y)/(t*d))/radius z = X
    rw [hrad]
    field_simp [htN,hdN]
    ring
  · change t*((X+Y)/(t*d)-(X-Y)/(t*d))/radius z = Y
    rw [hrad]
    field_simp [htN,hdN]
    ring
  · change (1-Complex.normSq z)/radius z = Z
    rw [hnr,hrad]
    field_simp [hdN]
    dsimp [d]
    ring

private theorem pureDickeState_trace (p : Option ℂ) : (pureDickeState p).trace = 1 := by
  cases p with
  | none =>
    simp [pureDickeState]
  | some z =>
    change (normalizedDicke z).trace = 1
    rw [normalizedDicke, Matrix.trace_smul, spinorProjector, Matrix.trace_vecMulVec]
    have hp (n : ℕ) : Complex.normSq (z^n) = Complex.normSq z ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]
    have hs : (∑ j : Fin 6, Complex.normSq (dicke z j)) = radius z ^ 5 := by
      simp only [dicke, Complex.normSq_mul, hp, weight, Complex.normSq_ofReal]
      norm_num [Fin.sum_univ_succ, Nat.choose, radius, Real.sq_sqrt]
      ring
    have ht : (dicke z ⬝ᵥ star (dicke z)) = (↑(radius z) : ℂ)^5 := by
      rw [← Complex.ofReal_pow, ← hs]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]
    rw [ht, smul_eq_mul, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (radius_pos z).ne'))

private theorem action_trace (X : Matrix (Fin 6) (Fin 6) ℂ) : (action X).trace = X.trace := by
  unfold action
  rw [Matrix.trace_sum]
  have hsum : (∑ r : Fin 7, (kraus r * X * (kraus r).conjTranspose).trace) =
      ((∑ r : Fin 7, (kraus r).conjTranspose * kraus r) * X).trace := by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact Matrix.trace_mul_cycle (kraus r) X (kraus r).conjTranspose
  rw [hsum, complete, Matrix.one_mul]

/-- Every signed unit Bloch input has a pure preparation. Its antipode fidelity
equals the Bloch polynomial, and the two equality cases identify the vertices
and the face normals. -/
theorem fiveKraus_bloch_fidelity (X Y Z : ℝ) (h : X^2+Y^2+Z^2=1) :
    let fidelity (p : Option ℂ) :=
      (((1 - pureInputRay p) * action (pureDickeState p)).trace).re
    ∃ p : Option ℂ, pureInputBloch p = ![X,Y,Z] ∧
      fidelity p = 1 - infidelity (X^2) (Y^2) (Z^2) ∧
      fidelity p ∈ Set.Icc (5/8) 1 ∧
      (fidelity p = 1 ↔ X^2=1/3 ∧ Y^2=1/3 ∧ Z^2=1/3) ∧
      (fidelity p = 5/8 ↔
        (X^2=1 ∧ Y^2=0 ∧ Z^2=0) ∨ (X^2=0 ∧ Y^2=1 ∧ Z^2=0) ∨
          (X^2=0 ∧ Y^2=0 ∧ Z^2=1)) := by
  let fidelity (p : Option ℂ) :=
    (((1 - pureInputRay p) * action (pureDickeState p)).trace).re
  let target (p : Option ℂ) :=
    pureInputBloch p = ![X,Y,Z] ∧
      fidelity p = 1 - infidelity (X^2) (Y^2) (Z^2) ∧
      fidelity p ∈ Set.Icc (5/8) 1 ∧
      (fidelity p = 1 ↔ X^2=1/3 ∧ Y^2=1/3 ∧ Z^2=1/3) ∧
      (fidelity p = 5/8 ↔
        (X^2=1 ∧ Y^2=0 ∧ Z^2=0) ∨ (X^2=0 ∧ Y^2=1 ∧ Z^2=0) ∨
          (X^2=0 ∧ Y^2=0 ∧ Z^2=1))
  change ∃ p, target p
  have makeAnswer (p : Option ℂ) (hcoord : pureInputBloch p = ![X,Y,Z])
      (hloss : ((pureInputRay p * action (pureDickeState p)).trace).re =
        infidelity (X^2) (Y^2) (Z^2)) : ∃ q, target q := by
    have hf : fidelity p = 1 - infidelity (X^2) (Y^2) (Z^2) := by
      unfold fidelity
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, action_trace,
        pureDickeState_trace, Complex.one_re, hloss]
    refine ⟨p, hcoord, hf, ?_, ?_, ?_⟩
    · rw [hf]
      have hbound := infidelity_mem_Icc (sq_nonneg X) (sq_nonneg Y) (sq_nonneg Z) h
      exact ⟨by linarith only [hbound.2], by linarith only [hbound.1]⟩
    · rw [hf, show 1 - infidelity (X^2) (Y^2) (Z^2) = 1 ↔
          infidelity (X^2) (Y^2) (Z^2) = 0 by constructor <;> intro H <;> linarith]
      exact infidelity_eq_zero_iff (sq_nonneg Y) (sq_nonneg Z) h
    · rw [hf, show 1 - infidelity (X^2) (Y^2) (Z^2) = 5/8 ↔
          infidelity (X^2) (Y^2) (Z^2) = 3/8 by constructor <;> intro H <;> linarith]
      exact infidelity_eq_three_eighths_iff (sq_nonneg X) (sq_nonneg Y) (sq_nonneg Z) h
  rcases bloch_coordinates_covered X Y Z h with ⟨rfl,rfl,rfl⟩ | ⟨z,hx,hy,hz⟩
  · apply makeAnswer none rfl
    simpa [pureInputRay, pureDickeState] using fiveKraus_pole_loss
  · refine makeAnswer (some z) ?_ ?_
    · funext i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
    · have hchart := fiveKraus_spinorChart_loss z
      dsimp [pureInputRay,pureDickeState]
      rw [hchart, faceSquares_eq z 0, faceSquares_eq z 1, faceSquares_eq z 2, hx, hy, hz]

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
