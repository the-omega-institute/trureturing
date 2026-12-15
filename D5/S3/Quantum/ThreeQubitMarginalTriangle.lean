/- GID: D5/S3/Quantum/ThreeQubitMarginalTriangle
   generality: G
   mirror-B: D5/B/S3/Quantum/ThreeQubitMarginalTriangle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-qubit marginal smaller eigenvalues of a three-qubit pure state obey triangle laws. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Triangle law for one-qubit marginals of a three-qubit pure state

For a unit vector `ψ ∈ ℂ² ⊗ ℂ² ⊗ ℂ²` with one-qubit reduced density matrices `ρ₁, ρ₂, ρ₃`,
the smaller eigenvalues `λᵢ` of `ρᵢ` satisfy `λ₁ ≤ λ₂ + λ₃` and its two cyclic variants.
-/

/- Library-search audit trail:
   * D5 contains three-qubit amplitude tensors in
     `Entanglement.ThreeQubitCabelloRefutation` and
     `Entanglement.ThreeQubitGeometricTangleRefutation`, and bipartite partial traces in
     `Information.PartialTraceMutualInformation`; repository searches of `Entanglement/Marginals`,
     `Entanglement/HiguchiSudbery` and the quantum tree for marginal spectra, polygon or triangle
     inequalities found no statement relating the three one-qubit marginal spectra.
   * Pinned Mathlib has no matrix partial trace and no closed form for `2 × 2` eigenvalues;
     `ContinuousLinearMap.rayleighQuotient` and the spectral theorem are stated for abstract
     self-adjoint operators. The proof uses `Matrix.det_fin_two`, `Complex.mul_conj`,
     `Complex.normSq_eq_norm_sq`, `norm_sum_le` and `Real.sq_sqrt` directly.
   * Literature: A. Higuchi, A. Sudbery, J. Szulc, Phys. Rev. Lett. 90, 107902 (2003),
     display (2), necessity direction for three qubits. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.ThreeQubitMarginalTriangle

open ComplexConjugate

/-- Computational-basis coefficients of a vector in `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
abbrev Amplitude := Fin 2 → Fin 2 → Fin 2 → ℂ

/-- The reduced density matrix of the first qubit, `ρ₁ = Tr₂₃ |ψ⟩⟨ψ|`. -/
def firstMarginal (ψ : Amplitude) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i i' => ∑ j, ∑ k, ψ i j k * conj (ψ i' j k)

/-- The reduced density matrix of the second qubit, `ρ₂ = Tr₁₃ |ψ⟩⟨ψ|`. -/
def secondMarginal (ψ : Amplitude) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun j j' => ∑ i, ∑ k, ψ i j k * conj (ψ i j' k)

/-- The reduced density matrix of the third qubit, `ρ₃ = Tr₁₂ |ψ⟩⟨ψ|`. -/
def thirdMarginal (ψ : Amplitude) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun k k' => ∑ i, ∑ j, ψ i j k * conj (ψ i j k')

/-- The smaller root `(1 - √(1 - 4 det ρ)) / 2` of `t² - t + det ρ`, the characteristic
polynomial of a trace-one `2 × 2` matrix. -/
def smallerEigenvalue (ρ : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * ρ.det.re)) / 2

/-! ### Quadratic forms of a trace-one Hermitian qubit matrix -/

/-- The quadratic form `x* ρ x`. -/
private def form (ρ : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2 → ℂ) : ℂ :=
  ∑ j, ∑ j', conj (x j) * ρ j j' * x j'

private def sqNorm (x : Fin 2 → ℂ) : ℝ := ∑ j, Complex.normSq (x j)

private theorem sqNorm_nonneg (x : Fin 2 → ℂ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (x j)

/-- The structural facts of a one-qubit density matrix used below. -/
private structure Qubit (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  im00 : (ρ 0 0).im = 0
  im11 : (ρ 1 1).im = 0
  herm : ρ 1 0 = conj (ρ 0 1)
  trace : (ρ 0 0).re + (ρ 1 1).re = 1

/-- For a trace-one Hermitian `ρ`, `1 - 4 det ρ = 4 ((p - 1/2)² + |c|²)`. -/
private theorem one_sub_four_det {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : Qubit ρ) :
    1 - 4 * ρ.det.re =
      4 * (((ρ 0 0).re - 1 / 2) ^ 2 + Complex.normSq (ρ 0 1)) := by
  have h11 : (ρ 1 1).re = 1 - (ρ 0 0).re := by linarith [h.trace]
  rw [Matrix.det_fin_two, h.herm]
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    h.im00, h.im11, h11, Complex.normSq_apply]
  ring

/-- The larger root equals `1/2 + √((p - 1/2)² + |c|²)`. -/
private theorem larger_eq {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : Qubit ρ) :
    1 - smallerEigenvalue ρ =
      1 / 2 + Real.sqrt (((ρ 0 0).re - 1 / 2) ^ 2 + Complex.normSq (ρ 0 1)) := by
  rw [smallerEigenvalue, one_sub_four_det h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  ring

private theorem form_re {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : Qubit ρ) (x : Fin 2 → ℂ) :
    (form ρ x).re =
      (ρ 0 0).re * Complex.normSq (x 0) + (1 - (ρ 0 0).re) * Complex.normSq (x 1) +
        2 * (conj (x 0) * ρ 0 1 * x 1).re := by
  have h11 : (ρ 1 1).re = 1 - (ρ 0 0).re := by linarith [h.trace]
  simp only [form, Fin.sum_univ_two, h.herm, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, h.im00, h.im11, h11, Complex.normSq_apply]
  ring

/-- Every value of the quadratic form is at most the larger root times `‖x‖²`. -/
private theorem form_le {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : Qubit ρ) (x : Fin 2 → ℂ) :
    (form ρ x).re ≤ (1 - smallerEigenvalue ρ) * sqNorm x := by
  rw [form_re h, larger_eq h, sqNorm, Fin.sum_univ_two]
  set p := (ρ 0 0).re
  set c := ρ 0 1
  set R := Real.sqrt ((p - 1 / 2) ^ 2 + Complex.normSq c)
  have hR : R ^ 2 = (p - 1 / 2) ^ 2 + Complex.normSq c :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  -- Real coordinates of the cross term.
  set u := c.re
  set v := c.im
  set S := Complex.normSq (x 0) - Complex.normSq (x 1)
  set T := 2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im)
  set U := 2 * ((x 0).re * (x 1).im - (x 0).im * (x 1).re)
  set N := Complex.normSq (x 0) + Complex.normSq (x 1)
  have hcross : 2 * (conj (x 0) * c * x 1).re = u * T - v * U := by
    simp only [T, U, u, v, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hN : S ^ 2 + T ^ 2 + U ^ 2 = N ^ 2 := by
    simp only [S, T, U, N, Complex.normSq_apply]; ring
  have hc : Complex.normSq c = u ^ 2 + v ^ 2 := by
    simp only [u, v, Complex.normSq_apply]; ring
  have hN0 : 0 ≤ N := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hcs : ((p - 1 / 2) * S + u * T - v * U) ^ 2 ≤ (R * N) ^ 2 := by
    rw [mul_pow, hR, hc, ← hN]
    nlinarith [sq_nonneg ((p - 1 / 2) * T - u * S), sq_nonneg ((p - 1 / 2) * U + v * S),
      sq_nonneg (u * U + v * T)]
  have hRN : 0 ≤ R * N := mul_nonneg hR0 hN0
  have hle : (p - 1 / 2) * S + u * T - v * U ≤ R * N := by nlinarith
  rw [hcross]
  simp only [S, N] at hle
  nlinarith

/-- The larger root is attained by a nonzero vector. -/
private theorem exists_top {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : Qubit ρ) :
    ∃ x : Fin 2 → ℂ, 0 < sqNorm x ∧
      (1 - smallerEigenvalue ρ) * sqNorm x ≤ (form ρ x).re := by
  have hμ := larger_eq h
  set p := (ρ 0 0).re with hpdef
  set c := ρ 0 1 with hcdef
  set R := Real.sqrt ((p - 1 / 2) ^ 2 + Complex.normSq c) with hRdef
  have hR : R ^ 2 = (p - 1 / 2) ^ 2 + Complex.normSq c :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  by_cases hc : c = 0
  · have hRabs : R = |p - 1 / 2| := by
      rw [hRdef, hc, Complex.normSq_zero, add_zero, Real.sqrt_sq_eq_abs]
    by_cases hp : 1 / 2 ≤ p
    · refine ⟨![1, 0], by simp [sqNorm], ?_⟩
      rw [form_re h, ← hpdef, hμ, hRabs, abs_of_nonneg (by linarith)]
      simp [sqNorm]
    · refine ⟨![0, 1], by simp [sqNorm], ?_⟩
      rw [form_re h, ← hpdef, hμ, hRabs, abs_of_neg (by linarith)]
      simp [sqNorm]
      linarith
  · have hcpos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hc
    refine ⟨![c, ((1 / 2 + R - p : ℝ) : ℂ)], ?_, ?_⟩
    · simp only [sqNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact add_pos_of_pos_of_nonneg hcpos (Complex.normSq_nonneg _)
    · rw [form_re h, ← hpdef, ← hcdef, hμ]
      simp only [sqNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.normSq_ofReal]
      have hcross : (conj c * c * ((1 / 2 + R - p : ℝ) : ℂ)).re =
          Complex.normSq c * (1 / 2 + R - p) := by
        rw [mul_comm (conj c) c, Complex.mul_conj]
        simp [Complex.mul_re]
      rw [hcross]
      apply le_of_eq
      linear_combination (1 / 2 + R - p) * hR

/-! ### The three one-qubit marginals -/

private theorem mul_conj_im (z : ℂ) : (z * conj z).im = 0 := by
  rw [Complex.mul_conj]; simp

private theorem mul_conj_re (z : ℂ) : (z * conj z).re = Complex.normSq z := by
  rw [Complex.mul_conj]; simp

private theorem firstMarginal_qubit (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) : Qubit (firstMarginal ψ) where
  im00 := by
    simp only [firstMarginal, Matrix.of_apply, Complex.im_sum, mul_conj_im, Finset.sum_const_zero]
  im11 := by
    simp only [firstMarginal, Matrix.of_apply, Complex.im_sum, mul_conj_im, Finset.sum_const_zero]
  herm := by
    simp only [firstMarginal, Matrix.of_apply, map_sum, map_mul, Complex.conj_conj]
    simp only [mul_comm]
  trace := by
    simp only [firstMarginal, Matrix.of_apply, Complex.re_sum, mul_conj_re]
    simpa [Fin.sum_univ_two] using hψ

private theorem secondMarginal_qubit (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) : Qubit (secondMarginal ψ) where
  im00 := by
    simp only [secondMarginal, Matrix.of_apply, Complex.im_sum, mul_conj_im, Finset.sum_const_zero]
  im11 := by
    simp only [secondMarginal, Matrix.of_apply, Complex.im_sum, mul_conj_im, Finset.sum_const_zero]
  herm := by
    simp only [secondMarginal, Matrix.of_apply, map_sum, map_mul, Complex.conj_conj]
    simp only [mul_comm]
  trace := by
    simp only [secondMarginal, Matrix.of_apply, Complex.re_sum, mul_conj_re]
    simp only [Fin.sum_univ_two] at hψ ⊢
    linarith

private theorem thirdMarginal_qubit (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) : Qubit (thirdMarginal ψ) where
  im00 := by
    simp only [thirdMarginal, Matrix.of_apply, Complex.im_sum, mul_conj_im, Finset.sum_const_zero]
  im11 := by
    simp only [thirdMarginal, Matrix.of_apply, Complex.im_sum, mul_conj_im, Finset.sum_const_zero]
  herm := by
    simp only [thirdMarginal, Matrix.of_apply, map_sum, map_mul, Complex.conj_conj]
    simp only [mul_comm]
  trace := by
    simp only [thirdMarginal, Matrix.of_apply, Complex.re_sum, mul_conj_re]
    simp only [Fin.sum_univ_two] at hψ ⊢
    linarith

/-- Writing a quadratic form of a marginal as a sum of squared contractions. -/
private theorem form_first (ψ : Amplitude) (w : Fin 2 → ℂ) :
    (form (firstMarginal ψ) w).re =
      ∑ j, ∑ k, Complex.normSq (∑ i, conj (w i) * ψ i j k) := by
  have : form (firstMarginal ψ) w =
      ((∑ j, ∑ k, Complex.normSq (∑ i, conj (w i) * ψ i j k) : ℝ) : ℂ) := by
    push_cast
    simp only [form, firstMarginal, Matrix.of_apply, ← Complex.mul_conj, Fin.sum_univ_two,
      map_add, map_mul, Complex.conj_conj]
    ring
  rw [this, Complex.ofReal_re]

private theorem form_second (ψ : Amplitude) (x : Fin 2 → ℂ) :
    (form (secondMarginal ψ) x).re =
      ∑ i, ∑ k, Complex.normSq (∑ j, conj (x j) * ψ i j k) := by
  have : form (secondMarginal ψ) x =
      ((∑ i, ∑ k, Complex.normSq (∑ j, conj (x j) * ψ i j k) : ℝ) : ℂ) := by
    push_cast
    simp only [form, secondMarginal, Matrix.of_apply, ← Complex.mul_conj, Fin.sum_univ_two,
      map_add, map_mul, Complex.conj_conj]
    ring
  rw [this, Complex.ofReal_re]

private theorem form_third (ψ : Amplitude) (y : Fin 2 → ℂ) :
    (form (thirdMarginal ψ) y).re =
      ∑ i, ∑ j, Complex.normSq (∑ k, conj (y k) * ψ i j k) := by
  have : form (thirdMarginal ψ) y =
      ((∑ i, ∑ j, Complex.normSq (∑ k, conj (y k) * ψ i j k) : ℝ) : ℂ) := by
    push_cast
    simp only [form, thirdMarginal, Matrix.of_apply, ← Complex.mul_conj, Fin.sum_univ_two,
      map_add, map_mul, Complex.conj_conj]
    ring
  rw [this, Complex.ofReal_re]

/-- Lagrange's identity for the contraction of one `2 × 2` block with `x ⊗ y`. -/
private theorem lagrange_identity (M : Fin 2 → Fin 2 → ℂ) (x y : Fin 2 → ℂ) :
    Complex.normSq (∑ j, ∑ k, conj (x j) * conj (y k) * M j k) +
        (∑ j, Complex.normSq (x j)) * (∑ k, Complex.normSq (y k)) *
          (∑ j, ∑ k, Complex.normSq (M j k)) -
        (∑ k, Complex.normSq (y k)) * (∑ k, Complex.normSq (∑ j, conj (x j) * M j k)) -
        (∑ j, Complex.normSq (x j)) * (∑ j, Complex.normSq (∑ k, conj (y k) * M j k)) =
      Complex.normSq (x 1 * y 1 * M 0 0 - x 1 * y 0 * M 0 1 - x 0 * y 1 * M 1 0 +
        x 0 * y 0 * M 1 1) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, Fin.sum_univ_two, map_add, map_sub, map_mul,
    Complex.conj_conj]
  ring

/-- Cauchy–Schwarz for four complex products. -/
private theorem cauchy_schwarz_four (a b : Fin 2 → Fin 2 → ℂ) :
    Complex.normSq (∑ j, ∑ k, a j k * b j k) ≤
      (∑ j, ∑ k, Complex.normSq (a j k)) * (∑ j, ∑ k, Complex.normSq (b j k)) := by
  have hle : ‖∑ j, ∑ k, a j k * b j k‖ ≤ ∑ j, ∑ k, ‖a j k‖ * ‖b j k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
  simp only [Complex.normSq_eq_norm_sq]
  simp only [Fin.sum_univ_two] at hle ⊢
  have h0 : 0 ≤ ‖a 0 0 * b 0 0 + a 0 1 * b 0 1 + (a 1 0 * b 1 0 + a 1 1 * b 1 1)‖ :=
    norm_nonneg _
  have hsq := pow_le_pow_left₀ h0 hle 2
  refine hsq.trans ?_
  nlinarith [sq_nonneg (‖a 0 0‖ * ‖b 0 1‖ - ‖a 0 1‖ * ‖b 0 0‖),
    sq_nonneg (‖a 0 0‖ * ‖b 1 0‖ - ‖a 1 0‖ * ‖b 0 0‖),
    sq_nonneg (‖a 0 0‖ * ‖b 1 1‖ - ‖a 1 1‖ * ‖b 0 0‖),
    sq_nonneg (‖a 0 1‖ * ‖b 1 0‖ - ‖a 1 0‖ * ‖b 0 1‖),
    sq_nonneg (‖a 0 1‖ * ‖b 1 1‖ - ‖a 1 1‖ * ‖b 0 1‖),
    sq_nonneg (‖a 1 0‖ * ‖b 1 1‖ - ‖a 1 1‖ * ‖b 1 0‖)]

/-- The triangle law for the first site against the other two. -/
private theorem first_le (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) :
    smallerEigenvalue (firstMarginal ψ) ≤
      smallerEigenvalue (secondMarginal ψ) + smallerEigenvalue (thirdMarginal ψ) := by
  have h1 := firstMarginal_qubit ψ hψ
  obtain ⟨x, hx, hxtop⟩ := exists_top (secondMarginal_qubit ψ hψ)
  obtain ⟨y, hy, hytop⟩ := exists_top (thirdMarginal_qubit ψ hψ)
  rw [form_second] at hxtop
  rw [form_third] at hytop
  set μ₁ := 1 - smallerEigenvalue (firstMarginal ψ)
  set μ₂ := 1 - smallerEigenvalue (secondMarginal ψ)
  set μ₃ := 1 - smallerEigenvalue (thirdMarginal ψ)
  set Nx := sqNorm x
  set Ny := sqNorm y
  -- The contraction of `ψ` with `x ⊗ y` on sites two and three.
  set w : Fin 2 → ℂ := fun i => ∑ j, ∑ k, conj (x j) * conj (y k) * ψ i j k
  set W := ∑ i, Complex.normSq (w i)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (w i)
  -- Lower bound from Lagrange's identity, summed over the first index.
  have hlow : Ny * (μ₂ * Nx) + Nx * (μ₃ * Ny) - Nx * Ny ≤ W := by
    have l0 := lagrange_identity (ψ 0) x y
    have l1 := lagrange_identity (ψ 1) x y
    have p0 := Complex.normSq_nonneg (x 1 * y 1 * ψ 0 0 0 - x 1 * y 0 * ψ 0 0 1 -
      x 0 * y 1 * ψ 0 1 0 + x 0 * y 0 * ψ 0 1 1)
    have p1 := Complex.normSq_nonneg (x 1 * y 1 * ψ 1 0 0 - x 1 * y 0 * ψ 1 0 1 -
      x 0 * y 1 * ψ 1 1 0 + x 0 * y 0 * ψ 1 1 1)
    have hNy : 0 ≤ Ny := sqNorm_nonneg y
    have hNx : 0 ≤ Nx := sqNorm_nonneg x
    have hscale := congrArg (fun t => Nx * Ny * t) hψ
    have a := mul_le_mul_of_nonneg_left hxtop hNy
    have b := mul_le_mul_of_nonneg_left hytop hNx
    simp only [W, w, Nx, Ny, sqNorm, Fin.sum_univ_two] at l0 l1 a b hscale ⊢
    linarith
  -- Upper bound from Cauchy–Schwarz and the top eigenvalue of the first marginal.
  have hup : W ≤ μ₁ * (Nx * Ny) := by
    have hcs := cauchy_schwarz_four (fun j k => conj (x j) * conj (y k))
      (fun j k => ∑ i, conj (w i) * ψ i j k)
    have hWeq :
        (∑ j, ∑ k, conj (x j) * conj (y k) * ∑ i, conj (w i) * ψ i j k) = (W : ℂ) := by
      simp only [W, w]
      push_cast
      simp only [← Complex.mul_conj, Fin.sum_univ_two, map_add, map_mul]
      ring
    have hxy : (∑ j, ∑ k, Complex.normSq (conj (x j) * conj (y k))) = Nx * Ny := by
      simp only [Nx, Ny, sqNorm, Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_conj]
      ring
    rw [hWeq, Complex.normSq_ofReal, hxy, ← form_first] at hcs
    have htop := form_le h1 w
    have hNw : sqNorm w = W := rfl
    rw [hNw] at htop
    have hNxy : 0 ≤ Nx * Ny := mul_nonneg (sqNorm_nonneg x) (sqNorm_nonneg y)
    -- `W² ≤ Nx Ny μ₁ W`.
    have hW2 : W * W ≤ μ₁ * (Nx * Ny) * W := by
      calc W * W ≤ Nx * Ny * (form (firstMarginal ψ) w).re := hcs
        _ ≤ Nx * Ny * (μ₁ * W) := mul_le_mul_of_nonneg_left htop hNxy
        _ = μ₁ * (Nx * Ny) * W := by ring
    rcases hW0.lt_or_eq with hWpos | hWzero
    · exact le_of_mul_le_mul_right (by linarith) hWpos
    · rw [← hWzero]
      have : 0 ≤ μ₁ := by
        rw [show μ₁ = 1 - smallerEigenvalue (firstMarginal ψ) from rfl, larger_eq h1]
        positivity
      exact mul_nonneg this hNxy
  have hxy : 0 < Nx * Ny := mul_pos hx hy
  have key : (μ₂ + μ₃ - 1) * (Nx * Ny) ≤ μ₁ * (Nx * Ny) := by nlinarith
  have := le_of_mul_le_mul_right key hxy
  simp only [μ₁, μ₂, μ₃] at this
  linarith

/-- Cyclic relabelling of the three sites. -/
private def rotate (ψ : Amplitude) : Amplitude := fun i j k => ψ j k i

private theorem rotate_normalized (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) :
    ∑ i, ∑ j, ∑ k, Complex.normSq (rotate ψ i j k) = 1 := by
  simp only [rotate, Fin.sum_univ_two] at hψ ⊢
  linarith

private theorem first_rotate (ψ : Amplitude) : firstMarginal (rotate ψ) = thirdMarginal ψ := rfl

private theorem second_rotate (ψ : Amplitude) :
    secondMarginal (rotate ψ) = firstMarginal ψ := by
  ext a b
  simp only [secondMarginal, firstMarginal, rotate, Matrix.of_apply]
  exact Finset.sum_comm

private theorem third_rotate (ψ : Amplitude) :
    thirdMarginal (rotate ψ) = secondMarginal ψ := by
  ext a b
  simp only [thirdMarginal, secondMarginal, rotate, Matrix.of_apply]
  exact Finset.sum_comm

/-- Both roots `1/2 ± R` are zeros of the characteristic determinant. -/
private theorem det_sub_root {ρ : Matrix (Fin 2) (Fin 2) ℂ} (h : Qubit ρ) (t : ℝ)
    (ht : (t - 1 / 2) ^ 2 = ((ρ 0 0).re - 1 / 2) ^ 2 + Complex.normSq (ρ 0 1)) :
    (ρ - (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  have h11 : (ρ 1 1).re = 1 - (ρ 0 0).re := by linarith [h.trace]
  rw [Matrix.det_fin_two]
  apply Complex.ext
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), h.herm, smul_eq_mul, mul_one,
      mul_zero, sub_zero, Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, h.im00, h.im11, h11,
      Complex.zero_re]
    rw [Complex.normSq_apply] at ht
    linear_combination ht
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), h.herm, smul_eq_mul, mul_one,
      mul_zero, sub_zero, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, h.im00, h.im11,
      Complex.zero_im]
    ring

private theorem first_spec (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) :
    (firstMarginal ψ - (smallerEigenvalue (firstMarginal ψ) : ℂ) • 1).det = 0 ∧
      (firstMarginal ψ -
          ((1 - smallerEigenvalue (firstMarginal ψ) : ℝ) : ℂ) • 1).det = 0 ∧
      0 ≤ smallerEigenvalue (firstMarginal ψ) ∧
      smallerEigenvalue (firstMarginal ψ) ≤ 1 - smallerEigenvalue (firstMarginal ψ) := by
  have h := firstMarginal_qubit ψ hψ
  have hμ := larger_eq h
  set p := (firstMarginal ψ 0 0).re with hpdef
  set c := firstMarginal ψ 0 1 with hcdef
  set R := Real.sqrt ((p - 1 / 2) ^ 2 + Complex.normSq c) with hRdef
  have hR : R ^ 2 = (p - 1 / 2) ^ 2 + Complex.normSq c :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hsmall : smallerEigenvalue (firstMarginal ψ) = 1 / 2 - R := by linarith
  -- Positivity of the determinant: `|ρ₀₁|² ≤ ρ₀₀ ρ₁₁` by Cauchy–Schwarz.
  have hcs : Complex.normSq c ≤ p * (1 - p) := by
    have hcs := cauchy_schwarz_four (ψ 0) (fun j k => conj (ψ 1 j k))
    have h11 : (firstMarginal ψ 1 1).re = 1 - p := by linarith [h.trace]
    have e0 : p = ∑ j, ∑ k, Complex.normSq (ψ 0 j k) := by
      simp only [hpdef, firstMarginal, Matrix.of_apply, Complex.re_sum, mul_conj_re]
    have e1 : 1 - p = ∑ j, ∑ k, Complex.normSq (conj (ψ 1 j k)) := by
      rw [← h11]
      simp only [firstMarginal, Matrix.of_apply, Complex.re_sum, mul_conj_re,
        Complex.normSq_conj]
    rw [← e0, ← e1] at hcs
    exact hcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact det_sub_root h _ (by rw [hsmall, ← hpdef, ← hcdef, ← hR]; ring)
  · exact det_sub_root h _ (by rw [hsmall, ← hpdef, ← hcdef, ← hR]; ring)
  · rw [hsmall]
    nlinarith [sq_nonneg (p - 1 / 2)]
  · rw [hsmall]; linarith

/-- For every unit three-qubit vector `ψ`, the smaller eigenvalues `λᵢ` of the three one-qubit
reduced density matrices satisfy all three triangle inequalities
`λ₁ ≤ λ₂ + λ₃`, `λ₂ ≤ λ₃ + λ₁` and `λ₃ ≤ λ₁ + λ₂`. -/
theorem marginal_smaller_eigenvalue_triangle (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) :
    smallerEigenvalue (firstMarginal ψ) ≤
        smallerEigenvalue (secondMarginal ψ) + smallerEigenvalue (thirdMarginal ψ) ∧
      smallerEigenvalue (secondMarginal ψ) ≤
        smallerEigenvalue (thirdMarginal ψ) + smallerEigenvalue (firstMarginal ψ) ∧
      smallerEigenvalue (thirdMarginal ψ) ≤
        smallerEigenvalue (firstMarginal ψ) + smallerEigenvalue (secondMarginal ψ) := by
  have hr := rotate_normalized ψ hψ
  have hrr := rotate_normalized (rotate ψ) hr
  have a := first_le (rotate ψ) hr
  have b := first_le (rotate (rotate ψ)) hrr
  simp only [first_rotate, second_rotate, third_rotate] at a b
  exact ⟨first_le ψ hψ, b, a⟩


/-- For every unit three-qubit vector `ψ` and each of its three one-qubit reduced density
matrices `ρ`, the numbers `smallerEigenvalue ρ` and `1 - smallerEigenvalue ρ` are zeros of the
characteristic determinant `det (ρ - t • 1)`, and
`0 ≤ smallerEigenvalue ρ ≤ 1 - smallerEigenvalue ρ`.
Hence `smallerEigenvalue ρ` is the smaller eigenvalue of `ρ`. -/
theorem marginal_smaller_eigenvalue_spec (ψ : Amplitude)
    (hψ : ∑ i, ∑ j, ∑ k, Complex.normSq (ψ i j k) = 1) :
    ∀ ρ ∈ ({firstMarginal ψ, secondMarginal ψ, thirdMarginal ψ} :
        Set (Matrix (Fin 2) (Fin 2) ℂ)),
      (ρ - (smallerEigenvalue ρ : ℂ) • 1).det = 0 ∧
        (ρ - ((1 - smallerEigenvalue ρ : ℝ) : ℂ) • 1).det = 0 ∧
        0 ≤ smallerEigenvalue ρ ∧ smallerEigenvalue ρ ≤ 1 - smallerEigenvalue ρ := by
  have hr := rotate_normalized ψ hψ
  have hrr := rotate_normalized (rotate ψ) hr
  intro ρ hρ
  rcases hρ with rfl | rfl | rfl
  · exact first_spec ψ hψ
  · have := first_spec (rotate (rotate ψ)) hrr
    rwa [first_rotate, third_rotate] at this
  · have := first_spec (rotate ψ) hr
    rwa [first_rotate] at this

end D5.S3.Quantum.ThreeQubitMarginalTriangle
