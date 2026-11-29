/- GID: D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/ConditionalPencil/PetzFilledConditionalResolvent
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: The kernel-filled conditional pencil yields an absolutely integrable trace-log representation. -/

import D5.S3.Quantum.Divergence.SpectralCeilingRelativeEntropy
import D5.S3.Quantum.Subentropy.UniformIntegrals
import D5.S3.Weil.ZetaLinear.Sylvester
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Kernel-filled Petz resolvent integral

For X = U diag(x) Uᴴ and Y = V diag(y) Vᴴ, use coordinates Vᴴ M U.
The filled right eigenvalue x' is x on x > 0 and 1 on x = 0.
Each coordinate (i,j) of the pencil is multiplication by yᵢ + v x'ⱼ,
and (Vᴴ X U)ᵢⱼ = (Vᴴ U)ᵢⱼ xⱼ. A kernel column therefore contributes zero.
After distributing Tr X with the overlap row sums, the scalar term for
x > 0 is x ((v + y/x)⁻¹ - (v + 1)⁻¹). Its integral is x (log x - log y).
The same overlap weights give the two CFC trace terms.

Mathlib's column vectorization orders the pair as (j,i).
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Divergence.CanonicalChannelDPI (diagonal_quadratic_form)
open D5.S3.Quantum.Divergence.SpectralCeilingRelativeEntropy
  (overlap overlap_weighted_row trace_cfc_product trace_self_cfc)
open D5.S3.Quantum.Subentropy.UniformIntegrals (reciprocal_difference)

namespace PetzFilledConditionalResolvent

private def kernelIndicator (x : ℝ) : ℝ := by
  classical
  exact if x = 0 then 1 else 0

def filledEigenvalue (x : ℝ) : ℝ := by
  classical
  exact if x = 0 then 1 else x

private theorem filledEigenvalue_pos {x : ℝ} (hx : 0 ≤ x) : 0 < filledEigenvalue x := by
  rcases hx.eq_or_lt with h | h
  · simp [filledEigenvalue, h.symm]
  · simpa [filledEigenvalue, h.ne'] using h

def scalarIntegrand (x y v : ℝ) : ℝ :=
  x ^ 2 / (y + v * filledEigenvalue x) - x / (1 + v)

private def reciprocalDifference (a v : ℝ) : ℝ := (v + a)⁻¹ - (v + 1)⁻¹

private theorem integral_reciprocalDifference {a : ℝ} (ha : 0 < a) :
    IntegrableOn (reciprocalDifference a) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), reciprocalDifference a v) = -Real.log a := by
  rcases le_total a 1 with h | h
  · change IntegrableOn (fun v : ℝ => (v + a)⁻¹ - (v + 1)⁻¹) (Ioi 0) ∧ _
    simpa only [one_div, Real.log_one, zero_sub, reciprocalDifference] using
      reciprocal_difference a 1 ha h
  · obtain ⟨hi, he⟩ := reciprocal_difference 1 a zero_lt_one h
    have hEq : reciprocalDifference a =
        fun v => -(1 / (v + 1) - 1 / (v + a)) := by
      funext v
      simp only [reciprocalDifference, one_div, neg_sub]
    rw [hEq]
    refine ⟨hi.neg, ?_⟩
    rw [integral_neg, he, Real.log_one, sub_zero]

/-- The entire scalar difference is integrable, including the zero column. -/
theorem integral_scalarIntegrand {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    IntegrableOn (scalarIntegrand x y) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), scalarIntegrand x y v) = x * (Real.log x - Real.log y) := by
  by_cases hx0 : x = 0
  · subst x
    have hz : scalarIntegrand 0 y = fun _ => 0 := by
      funext v
      simp [scalarIntegrand]
    rw [hz]
    simp
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  obtain ⟨hi, he⟩ := integral_reciprocalDifference (div_pos hy hx')
  have hEq : EqOn (scalarIntegrand x y)
      (fun v => x * reciprocalDifference (y / x) v) (Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    have h₁ : y + v * x ≠ 0 := (add_pos hy (mul_pos hv' hx')).ne'
    have h₂ : v + y / x ≠ 0 := (add_pos hv' (div_pos hy hx')).ne'
    have h₃ : v + 1 ≠ 0 := (add_pos hv' zero_lt_one).ne'
    have h₄ : 1 + v ≠ 0 := (add_pos zero_lt_one hv').ne'
    simp only [scalarIntegrand, filledEigenvalue, hx0, ite_false, reciprocalDifference]
    field_simp [hx0, h₁, h₂, h₃, h₄]
    ring
  refine ⟨IntegrableOn.congr_fun (hi.const_mul x) hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul, he,
    Real.log_div hy.ne' hx0]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private def diagReal {m : Type*} [DecidableEq m] (d : m → ℝ) : Matrix m m ℂ :=
  Matrix.diagonal fun i => (d i : ℂ)

private theorem specMap_eq {X : Matrix n n ℂ} (hX : X.IsHermitian) (f : ℝ → ℝ) :
    RHLinalg.specMap hX f =
      (hX.eigenvectorUnitary : Matrix n n ℂ) * diagReal (f ∘ hX.eigenvalues) *
        (hX.eigenvectorUnitary : Matrix n n ℂ)ᴴ := rfl

def kernelProjection {X : Matrix n n ℂ} (hX : X.IsHermitian) : Matrix n n ℂ :=
  RHLinalg.specMap hX kernelIndicator

theorem kernelProjection_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (kernelProjection hX).IsHermitian :=
  RHLinalg.specMap_isHermitian hX _

theorem kernelProjection_idempotent {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    kernelProjection hX * kernelProjection hX = kernelProjection hX := by
  have h : (kernelIndicator * kernelIndicator : ℝ → ℝ) = kernelIndicator := by
    funext x
    change kernelIndicator x * kernelIndicator x = kernelIndicator x
    by_cases hx : x = 0 <;> simp [kernelIndicator, hx]
  rw [kernelProjection, ← RHLinalg.specMap_mul, h]

/-- The fixed vectors of the Hermitian idempotent are exactly the kernel of X. -/
theorem kernelProjection_mulVec_eq_self_iff {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (z : n → ℂ) : kernelProjection hX *ᵥ z = z ↔ X *ᵥ z = 0 := by
  let U := hX.eigenvectorUnitary
  let A : Matrix n n ℂ := U
  let c := Aᴴ *ᵥ z
  have hA : A * Aᴴ = 1 := Unitary.coe_mul_star_self U
  have hinj : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := U))
  have hz : A *ᵥ c = z := by
    rw [show c = Aᴴ *ᵥ z from rfl, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hk : kernelProjection hX *ᵥ z = A *ᵥ (diagReal (kernelIndicator ∘ hX.eigenvalues) *ᵥ c) := by
    rw [kernelProjection, specMap_eq]
    simp only [c, A, U, ← Matrix.mulVec_mulVec]
  have hx : X *ᵥ z = A *ᵥ (diagReal hX.eigenvalues *ᵥ c) := by
    calc
      _ = RHLinalg.specMap hX id *ᵥ z := by rw [RHLinalg.specMap_id]
      _ = _ := by
        rw [specMap_eq]
        simp only [c, A, U, Function.id_comp, ← Matrix.mulVec_mulVec]
  have hdiag : diagReal (kernelIndicator ∘ hX.eigenvalues) *ᵥ c = c ↔
      diagReal hX.eigenvalues *ᵥ c = 0 := by
    simp only [funext_iff, diagReal, Matrix.mulVec_diagonal, Function.comp_apply, Pi.zero_apply]
    apply forall_congr'
    intro j
    by_cases hj : hX.eigenvalues j = 0
    · simp [kernelIndicator, hj]
    · have hjC : (hX.eigenvalues j : ℂ) ≠ 0 := by exact_mod_cast hj
      simp only [kernelIndicator, hj, ite_false, Complex.ofReal_zero, zero_mul,
        mul_eq_zero, hjC, false_or]
      exact eq_comm
  calc
    kernelProjection hX *ᵥ z = z ↔
        diagReal (kernelIndicator ∘ hX.eigenvalues) *ᵥ c = c := by
      rw [hk, ← hz]
      exact hinj.eq_iff
    _ ↔ diagReal hX.eigenvalues *ᵥ c = 0 := hdiag
    _ ↔ A *ᵥ (diagReal hX.eigenvalues *ᵥ c) = A *ᵥ (0 : n → ℂ) := hinj.eq_iff.symm
    _ ↔ X *ᵥ z = 0 := by rw [← hx, Matrix.mulVec_zero]

def filledRight {X : Matrix n n ℂ} (hX : X.IsHermitian) : Matrix n n ℂ :=
  X + kernelProjection hX

private theorem filledRight_eq_specMap {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    filledRight hX = RHLinalg.specMap hX filledEigenvalue := by
  have h (x : ℝ) : x + kernelIndicator x = filledEigenvalue x := by
    by_cases hx : x = 0 <;> simp [kernelIndicator, filledEigenvalue, hx]
  calc
    _ = RHLinalg.specMap hX id + RHLinalg.specMap hX kernelIndicator := by
      rw [RHLinalg.specMap_id, filledRight, kernelProjection]
    _ = _ := by
      unfold RHLinalg.specMap
      rw [← map_add, Matrix.diagonal_add]
      apply congrArg (fun M : Matrix n n ℂ =>
        Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hX.eigenvectorUnitary M)
      apply congrArg Matrix.diagonal
      funext j
      change (hX.eigenvalues j : ℂ) + (kernelIndicator (hX.eigenvalues j) : ℂ) =
        (filledEigenvalue (hX.eigenvalues j) : ℂ)
      rw [← Complex.ofReal_add, h]

/-- The matrix of L_Y + v R_Z under the full column vectorization. -/
def pencil (Y Z : Matrix n n ℂ) (v : ℝ) : Matrix (n × n) (n × n) ℂ :=
  (1 : Matrix n n ℂ) ⊗ₖ Y + (v : ℂ) • (Zᵀ ⊗ₖ (1 : Matrix n n ℂ))

theorem pencil_mulVec (Y Z M : Matrix n n ℂ) (v : ℝ) :
    pencil Y Z v *ᵥ M.vec = (Y * M + (v : ℂ) • (M * Z)).vec := by
  simp only [pencil, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_transpose, Matrix.one_mul,
    Matrix.vec_add, Matrix.vec_smul]

private def mixedBasis (U V : Matrix.unitaryGroup n ℂ) : Matrix (n × n) (n × n) ℂ :=
  (U : Matrix n n ℂ)ᵀ ⊗ₖ (V : Matrix n n ℂ)ᴴ

private theorem mixedBasis_mem (U V : Matrix.unitaryGroup n ℂ) :
    mixedBasis U V ∈ Matrix.unitaryGroup (n × n) ℂ :=
  Matrix.kronecker_mem_unitary
    (Matrix.transpose_mem_unitaryGroup_iff.mpr U.property)
    (show (V : Matrix n n ℂ)ᴴ ∈ Matrix.unitaryGroup n ℂ from (star V).property)

private theorem mixedBasis_pencil (U V : Matrix.unitaryGroup n ℂ)
    (Y Z : Matrix n n ℂ) (v : ℝ) :
    mixedBasis U V * pencil Y Z v * (mixedBasis U V)ᴴ =
      pencil ((V : Matrix n n ℂ)ᴴ * Y * (V : Matrix n n ℂ))
        ((U : Matrix n n ℂ)ᴴ * Z * (U : Matrix n n ℂ)) v := by
  have hUt : (U : Matrix n n ℂ)ᵀ * ((U : Matrix n n ℂ)ᴴ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, show (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) =
      1 from Unitary.coe_star_mul_self U, Matrix.transpose_one]
  have hV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self V
  simp only [mixedBasis, pencil, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUt, hV,
    Matrix.transpose_mul, Matrix.mul_assoc]

omit [Fintype n] in
private theorem pencil_diagonal (y x : n → ℝ) (v : ℝ) :
    pencil (diagReal y) (diagReal x) v = diagReal (fun k : n × n => y k.2 + v * x k.1) := by
  unfold pencil diagReal
  simp only [Matrix.diagonal_transpose, ← Matrix.diagonal_one,
    Matrix.diagonal_kronecker_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_add]
  apply congrArg Matrix.diagonal
  funext k
  simp only [Pi.smul_apply, one_mul, mul_one, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul]

private theorem pencil_spectral {X Y : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (v : ℝ) :
    pencil Y (filledRight hX) v =
      (mixedBasis hX.eigenvectorUnitary hY.eigenvectorUnitary)ᴴ *
        diagReal (fun k : n × n => hY.eigenvalues k.2 + v * filledEigenvalue (hX.eigenvalues k.1)) *
        mixedBasis hX.eigenvectorUnitary hY.eigenvectorUnitary := by
  let U := hX.eigenvectorUnitary
  let V := hY.eigenvectorUnitary
  let W := mixedBasis U V
  have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self V
  have hW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp (mixedBasis_mem U V)
  have hYdiag : (V : Matrix n n ℂ)ᴴ * Y * (V : Matrix n n ℂ) = diagReal hY.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, diagReal,
      RCLike.ofReal_eq_complex_ofReal, Function.comp_def, V] using
      hY.conjStarAlgAut_star_eigenvectorUnitary
  have hXdiag : (U : Matrix n n ℂ)ᴴ * filledRight hX * (U : Matrix n n ℂ) =
      diagReal (fun j => filledEigenvalue (hX.eigenvalues j)) := by
    rw [filledRight_eq_specMap, specMap_eq]
    calc
      _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          diagReal (filledEigenvalue ∘ hX.eigenvalues) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by
        simp only [U, Matrix.mul_assoc]
      _ = _ := by simp only [hU, Matrix.one_mul, Matrix.mul_one, Function.comp_def]
  have hD : W * pencil Y (filledRight hX) v * Wᴴ =
      diagReal (fun k : n × n => hY.eigenvalues k.2 + v * filledEigenvalue (hX.eigenvalues k.1)) := by
    rw [show W = mixedBasis U V from rfl, mixedBasis_pencil,
      hYdiag, hXdiag, pencil_diagonal]
  change pencil Y (filledRight hX) v = Wᴴ * _ * W
  rw [← hD]
  calc
    _ = (Wᴴ * W) * pencil Y (filledRight hX) v * (Wᴴ * W) := by
      rw [hW, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The filled pencil is strictly positive on the full matrix space for v ≥ 0. -/
theorem pencil_posDef {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosDef)
    {v : ℝ} (hv : 0 ≤ v) : (pencil Y (filledRight hX.isHermitian) v).PosDef := by
  rw [pencil_spectral hX.isHermitian hY.isHermitian]
  apply Matrix.PosDef.conjTranspose_mul_mul_same
  · unfold diagReal
    apply Matrix.PosDef.diagonal
    intro k
    exact Complex.zero_lt_real.mpr (add_pos_of_pos_of_nonneg (hY.eigenvalues_pos k.2)
      (mul_nonneg hv (filledEigenvalue_pos (hX.eigenvalues_nonneg k.1)).le))
  · let W : Matrix.unitaryGroup (n × n) ℂ :=
      ⟨_, mixedBasis_mem hX.isHermitian.eigenvectorUnitary hY.isHermitian.eigenvectorUnitary⟩
    exact Matrix.mulVec_injective_of_isUnit (Unitary.isUnit_coe (U := W))

/-- The real Hilbert–Schmidt pairing against the actual filled inverse. -/
def quadraticForm {X : Matrix n n ℂ} (hX : X.IsHermitian) (Y : Matrix n n ℂ) (v : ℝ) : ℝ :=
  RHLinalg.hermForm (pencil Y (filledRight hX) v)⁻¹ X.vec

private theorem hermForm_diagReal {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (w : m → ℂ) :
    RHLinalg.hermForm (diagReal d) w = ∑ k, d k * ‖w k‖ ^ 2 :=
  diagonal_quadratic_form d w

/-- Spectral expansion using the unfilled X as the pairing vector. -/
theorem quadraticForm_eq_sum {X Y : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosDef)
    {v : ℝ} (hv : 0 ≤ v) :
    quadraticForm hX.isHermitian Y v =
      ∑ j, ∑ i, (hX.isHermitian.eigenvalues j ^ 2 /
        (hY.isHermitian.eigenvalues i + v * filledEigenvalue (hX.isHermitian.eigenvalues j))) *
        overlap hX.isHermitian hY.isHermitian j i := by
  let U := hX.isHermitian.eigenvectorUnitary
  let V := hY.isHermitian.eigenvectorUnitary
  let A : Matrix n n ℂ := U
  let B : Matrix n n ℂ := V
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let W := mixedBasis U V
  let d (k : n × n) := y k.2 + v * filledEigenvalue (x k.1)
  have hW : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (mixedBasis_mem U V)
  have hWi : W⁻¹ = Wᴴ := Matrix.inv_eq_right_inv hW
  have hWHi : (Wᴴ)⁻¹ = W := Matrix.inv_eq_left_inv hW
  have hDi : (diagReal d)⁻¹ = diagReal (fun k => (d k)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    unfold diagReal
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext k
    have hk : 0 < d k := add_pos_of_pos_of_nonneg (hY.eigenvalues_pos k.2)
      (mul_nonneg hv (filledEigenvalue_pos (hX.eigenvalues_nonneg k.1)).le)
    have hkC : (d k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    change (((d k)⁻¹ : ℝ) : ℂ) * (d k : ℂ) = 1
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hkC]
  have hP : pencil Y (filledRight hX.isHermitian) v = Wᴴ * diagReal d * W :=
    pencil_spectral hX.isHermitian hY.isHermitian v
  have hInv : (pencil Y (filledRight hX.isHermitian) v)⁻¹ =
      Wᴴ * diagReal (fun k => (d k)⁻¹) * W := by
    simp only [hP, Matrix.mul_inv_rev, hWi, hWHi, hDi, Matrix.mul_assoc]
  have hAU : Aᴴ * A = 1 := Unitary.coe_star_mul_self U
  have hXA : X * A = A * diagReal x := by
    have hs : X = A * diagReal x * Aᴴ :=
      (RHLinalg.specMap_id hX.isHermitian).symm.trans (specMap_eq hX.isHermitian id)
    calc
      _ = (A * diagReal x * Aᴴ) * A := congrArg (fun M => M * A) hs
      _ = _ := by simp only [Matrix.mul_assoc, hAU, Matrix.mul_one]
  have hcoords : W *ᵥ X.vec = (Bᴴ * A * diagReal x).vec := by
    change (Aᵀ ⊗ₖ Bᴴ) *ᵥ X.vec = _
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose,
      Matrix.mul_assoc, hXA, ← Matrix.mul_assoc]
  have hOverlap (i j : n) : ‖(Bᴴ * A) i j‖ ^ 2 = overlap hX.isHermitian hY.isHermitian j i := by
    unfold overlap
    simp only [A, B, U, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, dotProduct, Pi.star_apply]
  rw [quadraticForm, hInv, RHLinalg.hermForm_conj, hermForm_diagReal, hcoords,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change (d (j,i))⁻¹ * ‖(Bᴴ * A * diagReal x) i j‖ ^ 2 = _
  rw [diagReal, Matrix.mul_diagonal, Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hX.eigenvalues_nonneg j), mul_pow, hOverlap]
  simp only [d, x, y, div_eq_mul_inv]
  ring

def shiftedIntegrand {X : Matrix n n ℂ} (hX : X.IsHermitian) (Y : Matrix n n ℂ) (v : ℝ) : ℝ :=
  quadraticForm hX Y v - X.trace.re / (1 + v)

theorem shiftedIntegrand_eq_sum {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) {v : ℝ} (hv : 0 ≤ v) :
    shiftedIntegrand hX.isHermitian Y v = ∑ j, ∑ i,
      scalarIntegrand (hX.isHermitian.eigenvalues j) (hY.isHermitian.eigenvalues i) v *
        overlap hX.isHermitian hY.isHermitian j i := by
  have hTr : X.trace.re = ∑ j, hX.isHermitian.eigenvalues j := by
    simpa using congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  have hShift : X.trace.re / (1 + v) = ∑ j, ∑ i,
      (hX.isHermitian.eigenvalues j / (1 + v)) * overlap hX.isHermitian hY.isHermitian j i := by
    rw [overlap_weighted_row, hTr, Finset.sum_div]
  rw [shiftedIntegrand, quadraticForm_eq_sum hX hY hv, hShift]
  simp only [scalarIntegrand, sub_mul, Finset.sum_sub_distrib]

/-- Full positive-axis integral for a PSD input and a PD left reference. -/
theorem integral_shiftedIntegrand {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    IntegrableOn (shiftedIntegrand hX.isHermitian Y) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), shiftedIntegrand hX.isHermitian Y v) =
        (X * (CFC.log X - CFC.log Y)).trace.re := by
  let x := hX.isHermitian.eigenvalues
  let y := hY.isHermitian.eigenvalues
  let w := overlap hX.isHermitian hY.isHermitian
  let f (j i : n) (v : ℝ) := scalarIntegrand (x j) (y i) v * w j i
  have hscalar (j i : n) := integral_scalarIntegrand (hX.eigenvalues_nonneg j) (hY.eigenvalues_pos i)
  have hf (j i : n) : IntegrableOn (f j i) (Ioi 0) :=
    (hscalar j i).1.mul_const (w j i)
  have hrow (j : n) : IntegrableOn (fun v => ∑ i, f j i v) (Ioi 0) :=
    integrable_finsetSum Finset.univ fun i _ => hf j i
  have hsum : EqOn (shiftedIntegrand hX.isHermitian Y)
      (fun v => ∑ j, ∑ i, f j i v) (Ioi 0) :=
    fun _ hv => shiftedIntegrand_eq_sum hX hY (le_of_lt hv)
  have hi : IntegrableOn (fun v => ∑ j, ∑ i, f j i v) (Ioi 0) :=
    integrable_finsetSum Finset.univ fun j _ => hrow j
  refine ⟨hi.congr_fun hsum.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsum]
  have hrowIntegral (j : n) :
      (∫ v in Ioi (0 : ℝ), ∑ i, f j i v) =
        ∑ i, (x j * (Real.log (x j) - Real.log (y i))) * w j i := by
    rw [integral_finsetSum Finset.univ (fun i _ => hf j i)]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ v in Ioi (0 : ℝ), scalarIntegrand (x j) (y i) v * w j i) = _
    rw [integral_mul_const, (hscalar j i).2]
  rw [integral_finsetSum Finset.univ (fun j _ => hrow j)]
  conv_lhs => simp only [hrowIntegral, mul_sub, sub_mul, Finset.sum_sub_distrib]
  change _ = (X * (cfc Real.log X - cfc Real.log Y)).trace.re
  have hCross := trace_cfc_product X Y hX.isHermitian hY.isHermitian (fun t : ℝ => t) Real.log
  have hid : cfc (fun t : ℝ => t) X = X := cfc_id ℝ X hX.isHermitian
  rw [hid] at hCross
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, trace_self_cfc X hX.isHermitian, hCross]
  change (∑ j, ∑ i, (x j * Real.log (x j)) * w j i) -
      (∑ j, ∑ i, (x j * Real.log (y i)) * w j i) = _
  rw [show (∑ j, ∑ i, (x j * Real.log (x j)) * w j i) = ∑ j, x j * Real.log (x j) from
    overlap_weighted_row hX.isHermitian hY.isHermitian (fun j => x j * Real.log (x j))]

end PetzFilledConditionalResolvent
