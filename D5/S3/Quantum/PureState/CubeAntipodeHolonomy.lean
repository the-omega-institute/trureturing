/- GID: D5/S3/Quantum/PureState/CubeAntipodeHolonomy
   generality: I
   mirror-B: D5/B/S3/Quantum/PureState/CubeAntipodeHolonomy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every improper orthogonal Bloch action has the exact same heralded attainable probabilities as the antipode. -/

import D5.S3.Quantum.PureState.CubeAntipodeOptimality
import D5.S3.Geometry.Lorentz.SL2CLorentzCover4D
import Batteries.Tactic.OpenPrivate

open Matrix
open scoped ComplexConjugate CStarAlgebra MatrixOrder ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.CubeAntipodeHolonomy

open CubeAntipodeOptimality (BitWords CubePromise fullAction spinorProjector tensorSpinor)
open CubeAntipodeInstruments.Four (target)
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open private canonicalCPOfPhyslib from D5.S3.Quantum.Foundation.FiniteKrausChannel

open OmegaMath.SU2EulerCover
open D5.S3.Geometry.Lorentz.SL2CLorentzCover4D (V4 pauliHerm lorentzVec
  lorentzOfSL2C lorentzOfSL2C_mul lorentzOfSL2C_mulVec pauliHerm_lorentzVec
  lorentzOfSL2C_rotZ lorentzOfSL2C_rotY)

private def withTime (t : ℝ) (v : Fin 3 → ℝ) : V4 := ![t, v 0, v 1, v 2]

private theorem rotation_z_action (θ t : ℝ) (v : Fin 3 → ℝ) :
    lorentzOfSL2C (rotZ θ) *ᵥ withTime t v = withTime t (rotZ3 θ *ᵥ v) := by
  rw [lorentzOfSL2C_rotZ]
  funext i
  fin_cases i <;> simp [withTime, rotZ3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_three]

private theorem rotation_y_action (θ t : ℝ) (v : Fin 3 → ℝ) :
    lorentzOfSL2C (rotY θ) *ᵥ withTime t v = withTime t (rotY3 θ *ᵥ v) := by
  rw [lorentzOfSL2C_rotY]
  funext i
  fin_cases i <;> simp [withTime, rotY3, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_three]

private theorem unitary_product {U W : H2} (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    (U * W)ᴴ * (U * W) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, one_mul, hW]

private theorem rotation_spinor (R : R3) (orthogonal : Rᵀ * R = 1) (proper : R.det = 1) :
    ∃ U : H2, Uᴴ * U = 1 ∧
      ∀ t v, U * pauliHerm (withTime t v) * Uᴴ = pauliHerm (withTime t (R *ᵥ v)) := by
  obtain ⟨α, β, γ, rfl⟩ := so3_euler R orthogonal proper
  refine ⟨(rotZ α * rotY β * rotZ γ : SL2C), ?_, fun t v => ?_⟩
  · simp only [Matrix.SpecialLinearGroup.coe_mul]
    exact unitary_product (unitary_product (rotZ_unitary α) (rotY_unitary β)) (rotZ_unitary γ)
  · rw [← pauliHerm_lorentzVec, ← lorentzOfSL2C_mulVec]
    simp only [lorentzOfSL2C_mul, ← Matrix.mulVec_mulVec, rotation_z_action, rotation_y_action]

private theorem neg_rotation (R : R3) (orthogonal : Rᵀ * R = 1) (improper : R.det = -1) :
    (-R)ᵀ * (-R) = 1 ∧ (-R).det = 1 := by
  constructor
  · simpa using orthogonal
  · rw [Matrix.det_neg, Fintype.card_fin, improper]
    norm_num

private noncomputable def rayBloch (z : ℂ) (u : ℝ) : Fin 3 → ℝ :=
  ![2 * z.re / (1 + u), 2 * z.im / (1 + u), (1 - u) / (1 + u)]

private noncomputable def blochDensity (v : Fin 3 → ℝ) : H2 :=
  (2 : ℂ)⁻¹ • pauliHerm (withTime 1 v)

private theorem reverse_spinor (R : R3) (orthogonal : Rᵀ * R = 1) (improper : R.det = -1) :
    ∃ U : H2, Uᴴ * U = 1 ∧
      ∀ v, U * blochDensity (-v) * Uᴴ = blochDensity (R *ᵥ v) := by
  obtain ⟨proper_orthogonal, proper⟩ := neg_rotation R orthogonal improper
  obtain ⟨U, unitary, sandwich⟩ := rotation_spinor (-R) proper_orthogonal proper
  refine ⟨U, unitary, fun v => ?_⟩
  simp only [blochDensity, Matrix.mul_smul, Matrix.smul_mul, sandwich, Matrix.neg_mulVec,
    Matrix.mulVec_neg, neg_neg]

private theorem antipode_bloch (z : ℂ) (u : ℝ) (h : CubePromise z u) :
    target z u = blochDensity (-rayBloch z u) := by
  have hd : 1 + u ≠ 0 := by linarith [h.1]
  have hn : z.re * z.re + z.im * z.im = u := by
    have reEq := congrArg Complex.re h.2.1
    simpa [Complex.mul_re, sub_eq_add_neg] using reEq
  change ((1 + (u : ℂ))⁻¹ : ℂ) • spinorProjector ![-conj z, (1 : ℂ)] = _
  have denominator : ((1 + (u : ℂ))⁻¹ : ℂ) = (((1 + u)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  have twoInv : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [denominator]
  have twoIndices (i : Fin 2) : i = 0 ∨ i = 1 := by
    have hv : i.val = 0 ∨ i.val = 1 := by omega
    exact hv.imp (fun x => Fin.ext x) (fun x => Fin.ext x)
  ext i j
  rcases twoIndices i with rfl | rfl <;> rcases twoIndices j with rfl | rfl <;>
    apply Complex.ext <;>
    simp only [spinorProjector, blochDensity, rayBloch, pauliHerm, withTime, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val,
      Pi.star_apply, Pi.neg_apply, Complex.star_def, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      twoInv] <;> field_simp [hd] <;> nlinarith [hn]

private noncomputable def outputCP (U : H2) :
    CompletelyPositiveMap (CStarMatrix (Fin 2) (Fin 2) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  canonicalCPOfPhyslib
    (PhyslibLeaf.MatrixMap.of_kraus (fun _ : Unit => U) (fun _ : Unit => U))
    (PhyslibLeaf.MatrixMap.of_kraus_isCompletelyPositive (fun _ : Unit => U))

private noncomputable def postcomposeCP {n : Nat}
    (U : H2)
    (Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ)) :
    CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  toLinearMap := (outputCP U).toLinearMap.comp Φ.toLinearMap
  map_cstarMatrix_nonneg' := by
    intro k M hM
    let K := outputCP U
    have after := K.map_cstarMatrix_nonneg (M.map Φ) (Φ.map_cstarMatrix_nonneg M hM)
    change 0 ≤ M.map (fun x => K (Φ x))
    have aligned : (M.map Φ).map K = M.map (fun x => K (Φ x)) := by
      ext i j
      rfl
    rw [← aligned]
    exact after

private theorem postcompose_action {n : Nat} (U : H2)
    (Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ)) (M : Matrix (BitWords n) (BitWords n) ℂ) :
    fullAction (postcomposeCP U Φ) M = U * fullAction Φ M * Uᴴ := by
  change PhyslibLeaf.MatrixMap.of_kraus (fun _ : Unit => U) (fun _ : Unit => U)
    (fullAction Φ M) = _
  simp [PhyslibLeaf.MatrixMap.of_kraus]

private theorem unitary_sandwich_trace (U M : H2) (h : Uᴴ * U = 1) :
    (U * M * Uᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, h, Matrix.one_mul]

/-- Output conjugation transports every exact heralded probability to any
orientation-reversing Bloch isometry, on the full tensor input space. -/
theorem improper_bloch_transport (R : R3) (orthogonal : Rᵀ * R = 1) (improper : R.det = -1)
    (n : Nat) (p : ℂ → ℝ → ℝ) :
    (∃ Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ M : Matrix (BitWords n) (BitWords n) ℂ, M.PosSemidef →
        (fullAction Φ M).trace.re ≤ M.trace.re) ∧
      (∀ z u, CubePromise z u → fullAction Φ
        ((((1 + (u : ℂ)) ^ n)⁻¹ : ℂ) • spinorProjector (tensorSpinor n z)) =
          (p z u : ℂ) • target z u)) ↔
    (∃ Φ : CompletelyPositiveMap (CStarMatrix (BitWords n) (BitWords n) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ M : Matrix (BitWords n) (BitWords n) ℂ, M.PosSemidef →
        (fullAction Φ M).trace.re ≤ M.trace.re) ∧
      (∀ z u, CubePromise z u → fullAction Φ
        ((((1 + (u : ℂ)) ^ n)⁻¹ : ℂ) • spinorProjector (tensorSpinor n z)) =
          (p z u : ℂ) • blochDensity (R *ᵥ rayBloch z u))) := by
  obtain ⟨U, unitary, sandwich⟩ := reverse_spinor R orthogonal improper
  have unitary' : U * Uᴴ = 1 := mul_eq_one_comm.mp unitary
  have swap (z : ℂ) (u : ℝ) (h : CubePromise z u) :
      U * target z u * Uᴴ = blochDensity (R *ᵥ rayBloch z u) := by
    rw [antipode_bloch z u h, sandwich]
  constructor
  · rintro ⟨Φ, trace, exactOutput⟩
    refine ⟨postcomposeCP U Φ, fun M hM => ?_, fun z u h => ?_⟩
    · rw [postcompose_action, unitary_sandwich_trace U _ unitary]
      exact trace M hM
    · rw [postcompose_action, exactOutput z u h, Matrix.mul_smul, Matrix.smul_mul, swap z u h]
  · rintro ⟨Φ, trace, exactOutput⟩
    refine ⟨postcomposeCP Uᴴ Φ, fun M hM => ?_, fun z u h => ?_⟩
    · rw [postcompose_action, unitary_sandwich_trace Uᴴ _ (by simpa using unitary')]
      exact trace M hM
    · rw [postcompose_action, exactOutput z u h, Matrix.mul_smul, Matrix.smul_mul,
        ← swap z u h, conjTranspose_conjTranspose]
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [unitary, one_mul, Matrix.mul_assoc, unitary, mul_one]


end D5.S3.Quantum.PureState.CubeAntipodeHolonomy
