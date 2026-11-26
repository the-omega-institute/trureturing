/- GID: D5/S3/Quantum/Semigroups/WuGibbsIsospectralTraceDistance
   generality: G
   mirror-B: D5/B/S3/Quantum/Semigroups/WuGibbsIsospectralTraceDistance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp entropy control of trace distance on the two-mode Gibbs isospectral orbit. -/

import D5.S3.Quantum.ProcessReconstruction.PureDistance
import D5.S3.Quantum.Entanglement.ConicalDesignConcurrenceComparability
import D5.S3.Quantum.Semigroups.WuCubicOccupationEntropyObstruction
import D5.S3.Quantum.QuantumChannels.PositiveFilterTransposeRefutation
import OmegaBuild.Commands

/-! Trace distance for the unitary orbit of the literal two-mode Gibbs density. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Semigroups.WuGibbsIsospectralTraceDistance

open _root_.Matrix
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace Kronecker Matrix.Norms.L2Operator
open D5.S3.Quantum.Foundation.FiniteTraceDistance
open D5.S3.Quantum.Entanglement.ConicalDesignConcurrenceComparability (traceNorm_smul_nonneg)
open D5.S3.Quantum.Semigroups.WuCubicOccupationEntropyObstruction (traceRelativeEntropy)

abbrev Occupation := Fin 2 × Fin 2
abbrev Mat := Matrix Occupation Occupation ℂ

private def weights (T : ℝ) (i : Occupation) : ℝ :=
  (![1, T, T, T ^ 2] (finProdFinEquiv i)) / (1 + T) ^ 2

/-- The normalized Gibbs matrix, ordered as vacuum, single occupations, double occupation. -/
def sigma (T : ℝ) : Mat := diagonal fun i => (weights T i : ℂ)

/-- The state on the same Gibbs isospectral orbit determined by the columns of `U`. -/
def rho (T : ℝ) (U : unitaryGroup Occupation ℂ) : Mat := U.val * sigma T * U.valᴴ

private def projector (x : Occupation → ℂ) : Mat := vecMulVec x (star x)

private def edge (U : unitaryGroup Occupation ℂ) (i : Occupation) : Mat :=
  projector (fun j => U.val j i) - projector (Pi.single i 1)

private def oddMass (U : unitaryGroup Occupation ℂ) (i : Occupation) : ℝ :=
  ‖U.val (0, 1) i‖ ^ 2 + ‖U.val (1, 0) i‖ ^ 2

/-- The unnormalized Gibbs occupation deficit from the two endpoint columns. -/
def occupationDeficit (T : ℝ) (U : unitaryGroup Occupation ℂ) : ℝ :=
  (T - 1) * ((oddMass U (0, 0) + 2 * ‖U.val (1, 1) (0, 0)‖ ^ 2) +
    T * (oddMass U (1, 1) + 2 * ‖U.val (0, 0) (1, 1)‖ ^ 2))

private theorem column_sum (U : unitaryGroup Occupation ℂ) (i : Occupation) :
    ∑ j, ‖U.val j i‖ ^ 2 = 1 := by
  have hu : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.prop
  have he := congrArg (fun A : Mat => (A i i).re) hu
  simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Pi.star_apply, Complex.star_def, Complex.conj_mul', map_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using he

private theorem edge_traceNorm (U : unitaryGroup Occupation ℂ) (i : Occupation) :
    traceNorm (edge U i) ≤ 2 * Real.sqrt (1 - ‖U.val i i‖ ^ 2) := by
  let y := EuclideanSpace.single i (1 : ℂ)
  let x := Matrix.toEuclideanCLM (𝕜 := ℂ) U.val y
  have hy : ‖y‖ = 1 := by simp [y]
  have hx : ‖x‖ = 1 := (UnitaryReconstruction.unitary_euclidean_norm U y).trans hy
  have hy' : (⇑y : Occupation → ℂ) = Pi.single i 1 := by
    ext j
    simp [y, Pi.single_apply]
  have hx' : (⇑x : Occupation → ℂ) = fun j => U.val j i := by
    rw [show (⇑x : Occupation → ℂ) = U.val *ᵥ ⇑y from Matrix.ofLp_toEuclideanCLM _ _, hy']
    ext j
    simp
  have hxy : ⟪y, x⟫_ℂ = U.val i i := by
    simp [y, EuclideanSpace.inner_single_left, congrFun hx' i]
  simpa only [edge, projector, hx', hy', hxy] using
    UnitaryReconstruction.traceNorm_pure_sub_le x y hx hy

private theorem projector_basis (i : Occupation) :
    projector (Pi.single i 1) = diagonal (Pi.single i 1) := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp_all [projector, vecMulVec_apply, diagonal_apply, Pi.single_apply, eq_comm]

private theorem conjugate_projector (U : unitaryGroup Occupation ℂ) (i : Occupation) :
    U.val * projector (Pi.single i 1) * U.valᴴ =
      projector (fun j => U.val j i) := by
  unfold projector
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [Matrix.mulVec_single_one]
  rfl

/-- Cancellation of the middle eigenvalue leaves exactly the two endpoint projector differences. -/
theorem rho_sub_sigma (T : ℝ) (U : unitaryGroup Occupation ℂ) :
    rho T U - sigma T =
      (-((T - 1) / (1 + T) ^ 2 : ℝ) : ℂ) • edge U (0, 0) +
      ((T * (T - 1) / (1 + T) ^ 2 : ℝ) : ℂ) • edge U (1, 1) := by
  let l : ℂ := ((T - 1) / (1 + T) ^ 2 : ℝ)
  let r : ℂ := (T * (T - 1) / (1 + T) ^ 2 : ℝ)
  let m : ℂ := (T / (1 + T) ^ 2 : ℝ)
  have hu : U.val * U.valᴴ = 1 := Unitary.mul_star_self_of_mem U.prop
  have hσ : sigma T = m • (1 : Mat) - l • projector (Pi.single (0, 0) 1) +
      r • projector (Pi.single (1, 1) 1) := by
    rw [sigma, projector_basis, projector_basis, ← diagonal_one, ← diagonal_smul,
      ← diagonal_smul, ← diagonal_smul, diagonal_sub, diagonal_add]
    congr 1
    funext ij
    obtain ⟨i, j⟩ := ij
    fin_cases i <;> fin_cases j <;>
      simp [weights, finProdFinEquiv, m, l, r, Pi.single_apply, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub] <;> push_cast <;> ring
  change rho T U - sigma T = (-l) • edge U (0, 0) + r • edge U (1, 1)
  simp only [rho, hσ, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hu, conjugate_projector,
    edge, smul_sub, neg_smul]
  abel

private theorem endpoint_traceNorm_le {T : ℝ} (hT : 1 < T)
    (U : unitaryGroup Occupation ℂ) :
    traceNorm (rho T U - sigma T) ≤
      2 * (T - 1) / (1 + T) ^ 2 *
        (Real.sqrt (1 - ‖U.val (0, 0) (0, 0)‖ ^ 2) +
          T * Real.sqrt (1 - ‖U.val (1, 1) (1, 1)‖ ^ 2)) := by
  have hl : 0 ≤ (T - 1) / (1 + T) ^ 2 := div_nonneg (sub_nonneg.mpr hT.le) (sq_nonneg _)
  have hr : 0 ≤ T * (T - 1) / (1 + T) ^ 2 := by
    rw [mul_div_assoc]
    exact mul_nonneg (by linarith) hl
  rw [rho_sub_sigma, neg_smul]
  apply (traceNorm_add_le _ _).trans
  rw [traceNorm_neg, traceNorm_smul_nonneg _ _ hl, traceNorm_smul_nonneg _ _ hr]
  calc
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (edge_traceNorm U (0, 0)) hl)
      (mul_le_mul_of_nonneg_left (edge_traceNorm U (1, 1)) hr)
    _ = _ := by ring

/-- The squared trace norm is controlled by the same occupation deficit as the entropy. -/
theorem traceNorm_sq_le {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    traceNorm (rho T U - sigma T) ^ 2 ≤
      4 * (T - 1) * (1 + T) * occupationDeficit T U / ((1 + T) ^ 2) ^ 2 := by
  let a := ‖U.val (0, 0) (0, 0)‖ ^ 2
  let b := ‖U.val (1, 1) (1, 1)‖ ^ 2
  let p := ‖U.val (1, 1) (0, 0)‖ ^ 2
  let q := ‖U.val (0, 0) (1, 1)‖ ^ 2
  let x := Real.sqrt (1 - a)
  let y := Real.sqrt (1 - b)
  have ha : 1 - a = oddMass U (0, 0) + p := by
    have he := column_sum U (0, 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at he
    dsimp [a, p, oddMass]
    linarith
  have hb : 1 - b = oddMass U (1, 1) + q := by
    have he := column_sum U (1, 1)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at he
    dsimp [b, q, oddMass]
    linarith
  have hx : x ^ 2 = 1 - a := Real.sq_sqrt (by rw [ha]; unfold oddMass p; positivity)
  have hy : y ^ 2 = 1 - b := Real.sq_sqrt (by rw [hb]; unfold oddMass q; positivity)
  have hT0 : 0 ≤ T := by linarith
  have hcs : (x + T * y) ^ 2 ≤ (1 + T) * (x ^ 2 + T * y ^ 2) := by
    nlinarith only [mul_nonneg hT0 (sq_nonneg (x - y))]
  have hmass : x ^ 2 + T * y ^ 2 ≤
      oddMass U (0, 0) + 2 * p + T * (oddMass U (1, 1) + 2 * q) := by
    rw [hx, hy, ha, hb]
    nlinarith only [sq_nonneg ‖U.val (1, 1) (0, 0)‖,
      mul_nonneg hT0 (sq_nonneg ‖U.val (0, 0) (1, 1)‖)]
  have hsq := pow_le_pow_left₀ (traceNorm_nonneg (rho T U - sigma T))
    (endpoint_traceNorm_le hT U) 2
  refine hsq.trans ?_
  change (2 * (T - 1) / (1 + T) ^ 2 * (x + T * y)) ^ 2 ≤ _
  calc
    _ = (2 * (T - 1) / (1 + T) ^ 2) ^ 2 * (x + T * y) ^ 2 := by ring
    _ ≤ (2 * (T - 1) / (1 + T) ^ 2) ^ 2 *
        ((1 + T) * (oddMass U (0, 0) + 2 * p + T * (oddMass U (1, 1) + 2 * q))) :=
      mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left hmass (by linarith))) (sq_nonneg _)
    _ = _ := by
      unfold occupationDeficit p q
      have hz : 1 + T ≠ 0 := by linarith
      field_simp [hz]
      ring

private theorem weights_pos {T : ℝ} (hT : 1 < T) (i : Occupation) : 0 < weights T i := by
  have ht : 0 < T := by linarith
  obtain ⟨i, j⟩ := i
  fin_cases i <;> fin_cases j <;> simp [weights, finProdFinEquiv] <;> positivity

private theorem sigma_posDef {T : ℝ} (hT : 1 < T) : (sigma T).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.pos_iff.mpr ⟨weights_pos hT i, rfl⟩

private theorem sigma_trace {T : ℝ} (hT : 1 < T) : (sigma T).trace = 1 := by
  rw [sigma, Matrix.trace_diagonal, ← Complex.ofReal_sum]
  congr 1
  simp [weights, Fintype.sum_prod_type, Fin.sum_univ_two, finProdFinEquiv]
  have hz : 1 + T ≠ 0 := by linarith
  field_simp [hz]

/-- Both states are faithful densities, so relative entropy uses the finite trace-log formula. -/
theorem faithful_densities {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    (sigma T).PosDef ∧ (sigma T).trace = 1 ∧ (rho T U).PosDef ∧ (rho T U).trace = 1 := by
  have hu : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.prop
  refine ⟨sigma_posDef hT, sigma_trace hT, ?_, ?_⟩
  · apply (sigma_posDef hT).mul_mul_conjTranspose_same
    intro x y hxy
    have hv : U.val * U.valᴴ = (1 : Mat) := Unitary.mul_star_self_of_mem U.prop
    have he := congrArg (fun z => z ᵥ* U.valᴴ) hxy
    simpa only [Matrix.vecMul_vecMul, hv, Matrix.vecMul_one] using he
  · rw [rho, Matrix.trace_mul_cycle, hu, Matrix.one_mul, sigma_trace hT]

private def charge : Occupation → ℝ :=
  fun i => ![-1, 0, 0, 1] (finProdFinEquiv i)

private def chargeMat : Mat := diagonal fun i => (charge i : ℂ)

private theorem log_sigma {T : ℝ} (hT : 1 < T) :
    CFC.log (sigma T) =
      (Real.log (T / (1 + T) ^ 2) : ℂ) • (1 : Mat) +
        (Real.log T : ℂ) • chargeMat := by
  have ht : T ≠ 0 := by linarith
  have hz : (1 + T) ^ 2 ≠ 0 := by positivity
  have hlog : CFC.log (sigma T) = diagonal fun i => (Real.log (weights T i) : ℂ) := by
    simpa [CFC.log, sigma, Function.comp_def] using
      Matrix.cfc_diagonal_real (𝕜 := ℂ) (weights T) Real.log
  rw [hlog, chargeMat, ← diagonal_one,
    ← diagonal_smul, ← diagonal_smul, diagonal_add]
  congr 1
  funext ij
  obtain ⟨i, j⟩ := ij
  fin_cases i <;> fin_cases j <;>
    simp [weights, charge, finProdFinEquiv, Real.log_div ht hz, Real.log_div (pow_ne_zero 2 ht) hz,
      Real.log_div one_ne_zero hz, Real.log_pow, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_neg] <;> ring

private theorem log_rho {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    CFC.log (rho T U) = U.val * CFC.log (sigma T) * U.valᴴ := by
  have hMap := StarAlgHomClass.map_cfc
    (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    (Unitary.conjStarAlgAut ℂ Mat U) Real.log (sigma T)
    (hf := (Set.toFinite (spectrum ℝ (sigma T))).continuousOn Real.log)
    (hφ := (Unitary.conjStarAlgAut ℂ Mat U).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional)
    (ha := (sigma_posDef hT).isHermitian)
    (hφa := by
      have h : IsSelfAdjoint (sigma T) := (sigma_posDef hT).isHermitian
      exact h.map (Unitary.conjStarAlgAut ℂ Mat U))
  simpa [CFC.log, rho, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hMap.symm

private theorem projector_trace_charge (x : Occupation → ℂ) :
    (projector x * chargeMat).trace.re = ‖x (1, 1)‖ ^ 2 - ‖x (0, 0)‖ ^ 2 := by
  simp [projector, chargeMat, charge, Matrix.trace, Matrix.mul_diagonal, finProdFinEquiv,
    Fintype.sum_prod_type, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, sub_eq_neg_add, add_comm]

/-- The finite Umegaki relative entropy on this orbit is `2h * M / Z`, with `2h = log T`. -/
theorem relativeEntropy_eq {T : ℝ} (hT : 1 < T) (U : unitaryGroup Occupation ℂ) :
    traceRelativeEntropy (rho T U) (sigma T) =
      Real.log T * occupationDeficit T U / (1 + T) ^ 2 := by
  have hu : U.valᴴ * U.val = 1 := Unitary.star_mul_self_of_mem U.prop
  have htr : ((rho T U - sigma T).trace) = 0 := by
    rw [Matrix.trace_sub, (faithful_densities hT U).2.2.2, sigma_trace hT, sub_self]
  have hself : (rho T U * CFC.log (rho T U)).trace =
      (sigma T * CFC.log (sigma T)).trace := by
    rw [log_rho hT U, rho]
    calc
      _ = (U.val * (sigma T * CFC.log (sigma T)) * U.valᴴ).trace := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val, hu, Matrix.one_mul]
      _ = _ := by rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul]
  have hcenter : traceRelativeEntropy (rho T U) (sigma T) =
      -Real.log T * ((rho T U - sigma T) * chargeMat).trace.re := by
    unfold traceRelativeEntropy
    rw [Matrix.mul_sub, Matrix.trace_sub, hself, ← Matrix.trace_sub, ← Matrix.sub_mul,
      ← neg_sub, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, log_sigma hT]
    simp [Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, htr, Complex.mul_re]
  have hlow : (edge U (0, 0) * chargeMat).trace.re =
      oddMass U (0, 0) + 2 * ‖U.val (1, 1) (0, 0)‖ ^ 2 := by
    have hcol := column_sum U (0, 0)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hcol
    simp [edge, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, projector_trace_charge,
      oddMass]
    linarith
  have hhigh : (edge U (1, 1) * chargeMat).trace.re =
      -(oddMass U (1, 1) + 2 * ‖U.val (0, 0) (1, 1)‖ ^ 2) := by
    have hcol := column_sum U (1, 1)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hcol
    simp [edge, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, projector_trace_charge,
      oddMass]
    linarith
  rw [hcenter, rho_sub_sigma]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, hlow, hhigh]
  unfold occupationDeficit
  ring

/-- Sharp entropy lower bound in squared trace norm on the two-mode Gibbs orbit. -/
theorem relativeEntropy_ge_traceNorm_sq {T : ℝ} (hT : 1 < T)
    (U : unitaryGroup Occupation ℂ) :
    (Real.log T / 2) * (1 + T) / (2 * (T - 1)) *
      traceNorm (rho T U - sigma T) ^ 2 ≤ traceRelativeEntropy (rho T U) (sigma T) := by
  have hc : 0 ≤ (Real.log T / 2) * (1 + T) / (2 * (T - 1)) :=
    div_nonneg (mul_nonneg (div_nonneg (Real.log_pos hT).le (by norm_num)) (by linarith))
      (by linarith)
  rw [relativeEntropy_eq hT]
  refine (mul_le_mul_of_nonneg_left (traceNorm_sq_le hT U) hc).trans_eq ?_
  have hz : 1 + T ≠ 0 := by linarith
  field_simp [ne_of_gt (sub_pos.mpr hT), hz]
  norm_num

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

private def rotation (c s : ℝ) : Qubit :=
  !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

/-- The attaining unitary rotates only the second mode. -/
def productRotation (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    unitaryGroup Occupation ℂ := by
  have hr : (rotation c s)ᴴ * rotation c s = 1 := by
    have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first | simpa [pow_two, add_comm] using hc | ring
  refine ⟨(1 : Qubit) ⊗ₖ rotation c s, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change ((1 : Qubit) ⊗ₖ rotation c s)ᴴ * ((1 : Qubit) ⊗ₖ rotation c s) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, hr, Matrix.one_kronecker_one]

private def signObservable (c s : ℝ) : Qubit :=
  !![(s : ℂ), -(c : ℂ); -(c : ℂ), -(s : ℂ)]

private theorem sign_hermitian (c s : ℝ) : (signObservable c s)ᴴ = signObservable c s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signObservable]

private theorem sign_sq (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    signObservable c s * signObservable c s = 1 := by
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signObservable, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    first | simpa [pow_two, add_comm] using hc | ring

private def localEffect (c s : ℝ) : Qubit :=
  (1 / 2 : ℂ) • (1 + signObservable c s)

/-- The effect for guessing the rotated state in the attaining measurement. -/
def productEffect (c s : ℝ) : Mat := (1 : Qubit) ⊗ₖ localEffect c s

private def localSigma (T : ℝ) : Qubit :=
  diagonal fun i => ((![1, T] i / (1 + T) : ℝ) : ℂ)

private theorem sigma_tensor (T : ℝ) :
    sigma T = localSigma T ⊗ₖ localSigma T := by
  rw [sigma, localSigma, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext ij
  obtain ⟨i, j⟩ := ij
  rw [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  fin_cases i <;> fin_cases j <;>
    simp [weights, finProdFinEquiv, div_mul_div_comm, pow_two, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm]

private theorem localSigma_trace {T : ℝ} (hT : 1 < T) : (localSigma T).trace = 1 := by
  rw [localSigma, Matrix.trace_diagonal, ← Complex.ofReal_sum]
  congr 1
  rw [Fin.sum_univ_two]
  change 1 / (1 + T) + T / (1 + T) = 1
  rw [← add_div]
  exact div_self (by linarith)

private theorem localSigma_psd {T : ℝ} (hT : 1 < T) : (localSigma T).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ ((![1, T] i / (1 + T) : ℝ) : ℂ)
  rw [← Complex.ofReal_zero, Complex.real_le_real]
  have ht : 0 < T := by linarith
  fin_cases i
  · change 0 ≤ 1 / (1 + T)
    positivity
  · change 0 ≤ T / (1 + T)
    positivity

private theorem rotation_sub_sigma {T : ℝ} (hT : 1 < T) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    rho T (productRotation c s hcs) - sigma T =
      (((T - 1) / (1 + T) * s : ℝ) : ℂ) • (localSigma T ⊗ₖ signObservable c s) := by
  have htwo : rotation c s * localSigma T * (rotation c s)ᴴ - localSigma T =
      (((T - 1) / (1 + T) * s : ℝ) : ℂ) • signObservable c s := by
    have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    have hz : (1 + (T : ℂ)) ≠ 0 := by exact_mod_cast (show (1 + T : ℝ) ≠ 0 by linarith)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, rotation, localSigma, signObservable] <;>
      norm_num [Matrix.diagonal_apply, Complex.star_def, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;>
      field_simp [hz] <;> ring_nf
    · linear_combination hc
    · linear_combination (T : ℂ) * hc
  rw [rho, sigma_tensor]
  change ((1 : Qubit) ⊗ₖ rotation c s) * (localSigma T ⊗ₖ localSigma T) *
      ((1 : Qubit) ⊗ₖ rotation c s)ᴴ - localSigma T ⊗ₖ localSigma T = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.kronecker_smul, ← htwo]
  ext i j
  simp [Matrix.kroneckerMap_apply, mul_sub]

private theorem localEffect_psd (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (localEffect c s).PosSemidef ∧ ((1 : Qubit) - localEffect c s).PosSemidef := by
  have he : (localEffect c s)ᴴ = localEffect c s := by
    simp [localEffect, Matrix.conjTranspose_smul, Complex.star_def, sign_hermitian]
  have hid : localEffect c s * localEffect c s = localEffect c s := by
    unfold localEffect
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, sign_sq c s hcs, smul_smul]
    module
  have hcomp : ((1 : Qubit) - localEffect c s) * (1 - localEffect c s) =
      1 - localEffect c s := by
    simp [Matrix.sub_mul, Matrix.mul_sub, hid]
  constructor
  · simpa only [he, hid] using Matrix.posSemidef_conjTranspose_mul_self (localEffect c s)
  · simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, he, hcomp] using
      Matrix.posSemidef_conjTranspose_mul_self ((1 : Qubit) - localEffect c s)

private theorem rotation_deficit (T c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    occupationDeficit T (productRotation c s hcs) = (T - 1) * (1 + T) * s ^ 2 := by
  simp [occupationDeficit, oddMass, productRotation, rotation, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Complex.norm_real, sq_abs]
  ring

/-- The product measurement attains the exact trace distance and maximizes the bias
over all binary effects. The bias is the difference of the two Born probabilities. -/
theorem productRotation_helstrom {T : ℝ} (hT : 1 < T) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) :
    let Δ := rho T (productRotation c s hcs) - sigma T
    let E := productEffect c s
    E.PosSemidef ∧ (1 - E).PosSemidef ∧
      IsGreatest {b : ℝ | ∃ F : Mat, F.PosSemidef ∧ (1 - F).PosSemidef ∧
        b = (F * Δ).trace.re} ((T - 1) / (1 + T) * s) ∧
      (E * Δ).trace.re = (T - 1) / (1 + T) * s ∧
      traceNorm Δ = 2 * ((T - 1) / (1 + T) * s) := by
  let Δ := rho T (productRotation c s hcs) - sigma T
  let k := (T - 1) / (1 + T) * s
  let A := localSigma T
  let B := signObservable c s
  let P := localEffect c s
  let Q : Qubit := 1 - P
  let E := productEffect c s
  change E.PosSemidef ∧ (1 - E).PosSemidef ∧ _ ∧ (E * Δ).trace.re = k ∧ traceNorm Δ = 2 * k
  have hk : 0 ≤ k := mul_nonneg (div_nonneg (sub_nonneg.mpr hT.le) (by linarith)) hs
  have hΔ : Δ = (k : ℂ) • (A ⊗ₖ B) := rotation_sub_sigma hT c s hcs
  have hA : A.PosSemidef := localSigma_psd hT
  have hAt : A.trace = 1 := localSigma_trace hT
  have hB : B * B = 1 := sign_sq c s hcs
  have hBt : B.trace = 0 := by simp [B, signObservable, Matrix.trace, Fin.sum_univ_two]
  have hP : P.PosSemidef := (localEffect_psd c s hcs).1
  have hQ : Q.PosSemidef := (localEffect_psd c s hcs).2
  have hPt : P.trace = 1 := by
    change ((1 / 2 : ℂ) • (1 + B)).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_add, hBt, add_zero, Matrix.trace_one]
    norm_num
  have hE : E = (1 : Qubit) ⊗ₖ P := rfl
  have hEc : 1 - E = (1 : Qubit) ⊗ₖ Q := by
    calc
      _ = ((1 : Qubit) ⊗ₖ (1 : Qubit)) - ((1 : Qubit) ⊗ₖ P) := by
        rw [Matrix.one_kronecker_one, hE]
      _ = _ := by
        ext i j
        simp only [Q, Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]
  have hbias : (E * Δ).trace.re = k := by
    have hpB : P * B = (1 / 2 : ℂ) • (B + 1) := by
      change ((1 / 2 : ℂ) • (1 + B)) * B = _
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hB]
    rw [hΔ, hE, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hpB, Matrix.trace_smul, Matrix.trace_kronecker,
      hAt, one_mul, Matrix.trace_smul, Matrix.trace_add, hBt, zero_add, Matrix.trace_one]
    norm_num
  have hNormLower : 2 * k ≤ traceNorm Δ := by
    let V : unitaryGroup Occupation ℂ := ⟨(1 : Qubit) ⊗ₖ B, Matrix.mem_unitaryGroup_iff'.mpr (by
      change ((1 : Qubit) ⊗ₖ B)ᴴ * ((1 : Qubit) ⊗ₖ B) = 1
      rw [Matrix.conjTranspose_kronecker, sign_hermitian, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, hB, Matrix.one_kronecker_one])⟩
    apply (traceNorm_eq_max_re_tr_U Δ).2
    refine ⟨V, ?_⟩
    change (((1 : Qubit) ⊗ₖ B) * Δ).trace.re = 2 * k
    rw [hΔ, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB,
      Matrix.trace_smul, Matrix.trace_kronecker, hAt, one_mul, Matrix.trace_one]
    norm_num [mul_comm]
  have hNorm : traceNorm Δ = 2 * k := by
    refine le_antisymm ?_ hNormLower
    have hbound := traceNorm_sq_le hT (productRotation c s hcs)
    rw [rotation_deficit] at hbound
    have heq : 4 * (T - 1) * (1 + T) * ((T - 1) * (1 + T) * s ^ 2) /
        ((1 + T) ^ 2) ^ 2 = (2 * k) ^ 2 := by
      have hz : 1 + T ≠ 0 := by linarith
      unfold k
      field_simp [hz]
      ring
    rw [heq] at hbound
    nlinarith [traceNorm_nonneg Δ]
  refine ⟨Matrix.PosSemidef.one.kronecker hP, ?_, ?_, hbias, hNorm⟩
  · rw [hEc]
    exact Matrix.PosSemidef.one.kronecker hQ
  · refine ⟨⟨E, Matrix.PosSemidef.one.kronecker hP, ?_, hbias.symm⟩, ?_⟩
    · rw [hEc]
      exact Matrix.PosSemidef.one.kronecker hQ
    · rintro _ ⟨F, hF, hFc, rfl⟩
      change (F * Δ).trace.re ≤ k
      have hsplit : A ⊗ₖ B = A ⊗ₖ P - A ⊗ₖ Q := by
        have hp : B = P - Q := by
          change B = (1 / 2 : ℂ) • (1 + B) - (1 - (1 / 2 : ℂ) • (1 + B))
          module
        rw [hp]
        ext i j
        simp [Matrix.kroneckerMap_apply, mul_sub]
      have hpositive := Complex.nonneg_iff.mp (hF.trace_mul_nonneg (hA.kronecker hQ))
      have hleft := (Complex.nonneg_iff.mp (hFc.trace_mul_nonneg (hA.kronecker hP))).1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re,
        Matrix.trace_kronecker, hAt, hPt, one_mul, Complex.one_re] at hleft
      rw [hΔ, hsplit, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul,
        Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re]
      exact (mul_le_mul_of_nonneg_left (by linarith [hpositive.1]) hk).trans_eq (mul_one _)

/-- Every second-mode rotation in the attaining family saturates the entropy bound. -/
theorem productRotation_saturates {T : ℝ} (hT : 1 < T) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) :
    let U := productRotation c s hcs
    traceRelativeEntropy (rho T U) (sigma T) =
      (Real.log T / 2) * (1 + T) / (2 * (T - 1)) *
        traceNorm (rho T U - sigma T) ^ 2 := by
  dsimp only
  rw [(productRotation_helstrom hT c s hcs hs).2.2.2.2, relativeEntropy_eq hT]
  rw [rotation_deficit]
  have hz : 1 + T ≠ 0 := by linarith
  field_simp [hz, ne_of_gt (sub_pos.mpr hT)]


/-- The entropy coefficient is the largest one valid for every unitary on the orbit. -/
theorem sharp_coefficient {T : ℝ} (hT : 1 < T) :
    IsGreatest {k : ℝ | ∀ U : unitaryGroup Occupation ℂ,
      k * traceNorm (rho T U - sigma T) ^ 2 ≤ traceRelativeEntropy (rho T U) (sigma T)}
      ((Real.log T / 2) * (1 + T) / (2 * (T - 1))) := by
  refine ⟨relativeEntropy_ge_traceNorm_sq hT, ?_⟩
  intro k hk
  have hcs : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  let U := productRotation 0 1 hcs
  have he := productRotation_saturates hT 0 1 hcs (by norm_num)
  have hn := (productRotation_helstrom hT 0 1 hcs (by norm_num)).2.2.2.2
  change traceRelativeEntropy (rho T U) (sigma T) = _ at he
  change traceNorm (rho T U - sigma T) = _ at hn
  have hp : 0 < traceNorm (rho T U - sigma T) ^ 2 := by
    rw [hn]
    have hgap : 0 < T - 1 := sub_pos.mpr hT
    have hsum : 0 < 1 + T := by linarith
    positivity
  have hb := hk U
  rw [he] at hb
  exact le_of_mul_le_mul_right hb hp


end D5.S3.Quantum.Semigroups.WuGibbsIsospectralTraceDistance
