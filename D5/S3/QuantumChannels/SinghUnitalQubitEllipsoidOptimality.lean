/- GID: D5/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/SinghUnitalQubitEllipsoidOptimality
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The maximally mixed state is optimal for unital qubit weighted ellipsoid bounds. -/

import D5.S3.Quantum.Foundation.FiniteStateChannel
import D5.S3.Quantum.Information.Pauli.PauliMatrix
import D5.S3.Quantum.Schatten.CompoundMatrices
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.EReal.Basic
import D5.S3.Quantum.Schatten.PowerMajorization
import D5.S3.Quantum.Schatten.SingularValueOrder
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-! Optimality of the maximally mixed qubit state for Satvik Singh's weighted
ellipsoid bound (arXiv:2606.05032v1, Section 4.1, equations (4.11)-(4.12)). -/

noncomputable section

namespace D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev Channel := QuantumChannel (Fin 2) (Fin 2)

/-- The source's full-rank trace-one positive states; no reference-state eigenbasis is fixed. -/
abbrev ReferenceState :=
  {σ : DensityState (Fin 2) // (CStarMatrix.ofMatrix.symm σ.1).PosDef}

def stateMatrix (σ : ReferenceState) : QubitMatrix := CStarMatrix.ofMatrix.symm σ.1.1

/-- On Hermitian arguments this is exactly the real Hilbert-Schmidt product Tr(XY). -/
def hsInner (X Y : QubitMatrix) : ℝ := (Matrix.trace (X * Y)).re

/-- The canonical CPTP owner acts on the source's matrix carrier
through its type-copy equivalence. -/
def applyChannel (N : Channel) (X : QubitMatrix) : QubitMatrix :=
  CStarMatrix.ofMatrix.symm (N.toCompletelyPositiveMap (CStarMatrix.ofMatrix X))

def IsUnital (N : Channel) : Prop := applyChannel N 1 = 1

/-- The normalized Pauli basis I, X, Y, Z divided by sqrt(2). -/
def pauliHS (a : Fin 4) : QubitMatrix :=
  ((Real.sqrt 2)⁻¹ : ℂ) • pauliMatrix
    (match a.val with | 0 => .I | 1 => .X | 2 => .Y | _ => .Z)

/-- The real matrix of a Hermiticity-preserving map in the orthonormal Pauli basis. -/
def hsMatrix (f : QubitMatrix → QubitMatrix) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => (hsInner (pauliHS a) (f (pauliHS b)) : ℂ)

/-- For a unital channel the full matrix is diag(1,T); this is its Bloch block T. -/
def blochMatrix (N : Channel) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => (hsMatrix (applyChannel N) a.succ b.succ).re

/-- Spectral powers of the source matrix, using the existing positive-operator calculus. -/
def statePower (σ : QubitMatrix) (p : ℝ) : QubitMatrix :=
  CFC.rpow σ p

def phi (σ Y : QubitMatrix) : QubitMatrix :=
  statePower σ (-(1 / 4 : ℝ)) * Y * statePower σ (-(1 / 4 : ℝ))

def weight (σ Y : QubitMatrix) : QubitMatrix :=
  statePower σ (-(1 / 2 : ℝ)) * Y * statePower σ (-(1 / 2 : ℝ))

def weightedInner (σ Y Z : QubitMatrix) : ℝ := hsInner Y (weight σ Z)

/-- The Hilbert-Schmidt adjoint, expanded in the fixed orthonormal Pauli basis. -/
def hsAdjoint (N : Channel) (Y : QubitMatrix) : QubitMatrix :=
  ∑ a : Fin 4, Matrix.trace (applyChannel N (pauliHS a) * Y) • pauliHS a

def weightedAdjoint (N : Channel) (σ Y : QubitMatrix) : QubitMatrix :=
  hsAdjoint N (weight σ Y)

/-- The three ordinary singular values of the source's Bloch matrix T. -/
def blochSingular (N : Channel) : Fin 3 → ℝ :=
  singularValuesSorted (fun a b : Fin 3 => (blochMatrix N a b : ℂ))

/-- The source fixes s_0=1 and s_1,s_2,s_3 to be the singular values of T. -/
def ordinarySingular (N : Channel) : Fin 4 → ℝ :=
  ![1, blochSingular N 0, blochSingular N 1, blochSingular N 2]

def weightedSingular (N : Channel) (σ : QubitMatrix) : Fin 4 → ℝ :=
  singularValuesSorted (hsMatrix (fun Y => phi σ (applyChannel N Y)))

def mixed : QubitMatrix := (1 / 2 : ℂ) • (1 : QubitMatrix)

/-- Extended logarithm: the branch at zero is minus infinity.
On the claim's domain the sum is positive. -/
def log2 (x : ℝ) : EReal := if 0 < x then (Real.logb 2 x : EReal) else ⊥

def powerSum (N : Channel) (σ : QubitMatrix) (t : ℝ) : ℝ :=
  ∑ a : Fin 4, (weightedSingular N σ a) ^ t

def stateInf (N : Channel) (σ : QubitMatrix) : EReal :=
  ⨅ (t : ℝ) (_ : 0 < t), log2 (powerSum N σ t)

def jointInf (N : Channel) : EReal := ⨅ σ : ReferenceState, stateInf N (stateMatrix σ)

def scaledInf (N : Channel) : EReal :=
  ⨅ (t : ℝ) (_ : 0 < t), log2 ((2 : ℝ) ^ (t / 2) *
    ∑ a : Fin 4, (ordinarySingular N a) ^ t)

def shiftedInf (N : Channel) : EReal :=
  ⨅ (t : ℝ) (_ : 0 < t), ((t / 2 : ℝ) : EReal) +
    log2 (1 + (ordinarySingular N 1) ^ t +
      (ordinarySingular N 2) ^ t + (ordinarySingular N 3) ^ t)

/-- Singh's unnumbered conjecture, Section 4.1, equations (4.11)-(4.12).
The first equality spells out restriction to I/2;
the remaining equalities are the displayed formula.
All exponents are real and strictly positive. In particular Real.rpow uses 0^t = 0 here. -/
def claim : Prop :=
  ∀ N : Channel, IsUnital N →
    jointInf N = stateInf N mixed ∧
    stateInf N mixed = scaledInf N ∧
    scaledInf N = shiftedInf N

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open D5.S3.Quantum.FiniteDimensional (qubitX qubitZ)

private lemma sqrt_two_complex_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

private lemma pauli_hermitian (a : Fin 4) : (pauliHS a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliHS, pauliMatrix, qubitX, qubitZ,
      Matrix.conjTranspose_apply]

private lemma pauli_orthogonal (a b : Fin 4) :
    Matrix.trace (pauliHS a * pauliHS b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauliHS, pauliMatrix, qubitX, qubitZ, Matrix.trace,
      Fin.sum_univ_two] <;>
    ring_nf <;> norm_num [sqrt_two_complex_sq, Complex.I_sq]

private lemma pauli_expansion (X : QubitMatrix) :
    ∑ a : Fin 4, Matrix.trace (pauliHS a * X) • pauliHS a = X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliHS, pauliMatrix, qubitX, qubitZ, Matrix.trace,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.sum_apply,
      Matrix.smul_apply] <;>
    ring_nf <;> norm_num [sqrt_two_complex_sq, Complex.I_sq] <;> ring

private lemma channel_smul (N : Channel) (z : ℂ) (X : QubitMatrix) :
    applyChannel N (z • X) = z • applyChannel N X := by
  exact map_smul N.toCompletelyPositiveMap z _

private lemma channel_trace (N : Channel) (X : QubitMatrix) :
    Matrix.trace (applyChannel N X) = Matrix.trace X :=
  N.trace_preserving (CStarMatrix.ofMatrix X)

private lemma channel_hermitian (N : Channel) (X : QubitMatrix) (hX : X.IsHermitian) :
    (applyChannel N X).IsHermitian := by
  let : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin 2) (Fin 2) ℂ)
      IsSelfAdjoint := Matrix.IsHermitian.instContinuousFunctionalCalculus
  let : SelfAdjointDecompose (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    { exists_nonneg_sub_nonneg := by
        intro a ha
        exact ⟨a⁺, a⁻, CFC.posPart_nonneg a, CFC.negPart_nonneg a,
          (CFC.posPart_sub_negPart a ha).symm⟩ }
  have h : IsSelfAdjoint (CStarMatrix.ofMatrix X) := hX
  exact h.map' N.toCompletelyPositiveMap


private lemma hsInner_trace (X Y : QubitMatrix) (hX : X.IsHermitian)
    (hY : Y.IsHermitian) : (hsInner X Y : ℂ) = Matrix.trace (X * Y) := by
  apply Complex.conj_eq_iff_re.mp
  change star (Matrix.trace (X * Y)) = Matrix.trace (X * Y)
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.eq,
    Matrix.trace_mul_comm]

private def channelLinear (N : Channel) : QubitMatrix →ₗ[ℂ] QubitMatrix :=
  (CStarMatrix.ofMatrixₗ.symm (R := ℂ)).toLinearMap.comp
    (N.toCompletelyPositiveMap.toLinearMap.comp
      (CStarMatrix.ofMatrixₗ (R := ℂ)).toLinearMap)

private lemma hsMatrix_comp (f g : QubitMatrix →ₗ[ℂ] QubitMatrix)
    (hg : ∀ X, X.IsHermitian → (g X).IsHermitian) :
    hsMatrix (f.comp g) = hsMatrix f * hsMatrix g := by
  ext a b
  simp only [hsMatrix, hsInner, Matrix.mul_apply, LinearMap.comp_apply]
  have hgb : g (pauliHS b) =
      ∑ c : Fin 4, ((Matrix.trace (pauliHS c * g (pauliHS b))).re : ℂ) • pauliHS c := by
    conv_lhs => rw [← pauli_expansion (g (pauliHS b))]
    apply Finset.sum_congr rfl
    intro c _
    rw [← hsInner_trace _ _ (pauli_hermitian c) (hg _ (pauli_hermitian b))]
    rfl
  conv_lhs => rw [hgb]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_sum,
    Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro c _
  ring

private def spinFlip (X : QubitMatrix) : QubitMatrix := Matrix.trace X • 1 - X

private def spinMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, -1, -1, -1]

private lemma spinFlip_channel (N : Channel) (hN : IsUnital N) (X : QubitMatrix) :
    applyChannel N (spinFlip X) = spinFlip (applyChannel N X) := by
  change channelLinear N (Matrix.trace X • 1 - X) = _
  rw [map_sub, map_smul]
  change Matrix.trace X • applyChannel N 1 - applyChannel N X = _
  rw [hN]
  unfold spinFlip
  rw [channel_trace]

private lemma spinFlip_pauli (a : Fin 4) :
    spinFlip (pauliHS a) = (![1, -1, -1, -1] a : ℂ) • pauliHS a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spinFlip, pauliHS, pauliMatrix, qubitX, qubitZ, Matrix.trace,
      Fin.sum_univ_two] <;> ring

private lemma hsMatrix_spinFlip : hsMatrix spinFlip = spinMatrix := by
  ext a b
  simp only [hsMatrix, hsInner, spinFlip_pauli, Matrix.mul_smul,
    Matrix.trace_smul, pauli_orthogonal]
  fin_cases a <;> fin_cases b <;> norm_num [spinMatrix]

private lemma hsMatrix_congruence_hermitian (B : QubitMatrix) :
    (hsMatrix (fun X => B * X * B)).IsHermitian := by
  ext a b
  change star (hsInner (pauliHS b) (B * pauliHS a * B) : ℂ) =
    (hsInner (pauliHS a) (B * pauliHS b * B) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal]
  congr 1
  unfold hsInner
  congr 1
  simpa only [Matrix.mul_assoc] using
    Matrix.trace_mul_comm (pauliHS b * B) (pauliHS a * B)

private def spinLinear : QubitMatrix →ₗ[ℂ] QubitMatrix where
  toFun := spinFlip
  map_add' X Y := by
    simp only [spinFlip, Matrix.trace_add, add_smul, sub_add_sub_comm]
  map_smul' z X := by
    simp only [spinFlip, Matrix.trace_smul, smul_sub, smul_smul, smul_eq_mul,
      RingHom.id_apply]

private lemma spin_hermitian (X : QubitMatrix) (hX : X.IsHermitian) :
    (spinFlip X).IsHermitian := by
  apply Matrix.IsHermitian.sub _ hX
  apply Matrix.IsHermitian.smul Matrix.isHermitian_one
  change star (Matrix.trace X) = Matrix.trace X
  rw [← Matrix.trace_conjTranspose, hX.eq]

private def congruenceLinear (B : QubitMatrix) : QubitMatrix →ₗ[ℂ] QubitMatrix where
  toFun X := B * X * B
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private lemma congruence_hermitian (B : QubitMatrix) (hB : B.IsHermitian)
    (X : QubitMatrix) (hX : X.IsHermitian) : (B * X * B).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB.eq, hX.eq,
    Matrix.mul_assoc]

private lemma hsMatrix_smul_real (f : QubitMatrix → QubitMatrix) (r : ℝ) :
    hsMatrix (fun X => (r : ℂ) • f X) = (r : ℂ) • hsMatrix f := by
  ext a b
  simp [hsMatrix, hsInner, Matrix.trace_smul]

private lemma hsMatrix_channel_commutes (N : Channel) (hN : IsUnital N) :
    Commute (hsMatrix (applyChannel N)) spinMatrix := by
  change hsMatrix (applyChannel N) * spinMatrix =
    spinMatrix * hsMatrix (applyChannel N)
  rw [← hsMatrix_spinFlip]
  change hsMatrix (channelLinear N) * hsMatrix spinLinear =
    hsMatrix spinLinear * hsMatrix (channelLinear N)
  rw [← hsMatrix_comp (channelLinear N) spinLinear spin_hermitian,
    ← hsMatrix_comp spinLinear (channelLinear N) (channel_hermitian N)]
  apply congrArg hsMatrix
  funext X
  exact spinFlip_channel N hN X

private lemma channel_pauli_zero (N : Channel) (hN : IsUnital N) :
    applyChannel N (pauliHS 0) = pauliHS 0 := by
  change applyChannel N (((Real.sqrt 2)⁻¹ : ℂ) • 1) =
    ((Real.sqrt 2)⁻¹ : ℂ) • 1
  rw [channel_smul, hN]

private lemma hsMatrix_channel_first_column (N : Channel) (hN : IsUnital N)
    (a : Fin 4) : hsMatrix (applyChannel N) a 0 = if a = 0 then 1 else 0 := by
  unfold hsMatrix
  rw [channel_pauli_zero N hN]
  simp only [hsInner, pauli_orthogonal]
  split_ifs <;> norm_num

private lemma hsMatrix_channel_first_row (N : Channel) (b : Fin 4) :
    hsMatrix (applyChannel N) 0 b = if 0 = b then 1 else 0 := by
  have htrace : Matrix.trace (pauliHS 0 * applyChannel N (pauliHS b)) =
      Matrix.trace (pauliHS 0 * pauliHS b) := by
    change Matrix.trace ((((Real.sqrt 2)⁻¹ : ℂ) • 1) * _) =
      Matrix.trace ((((Real.sqrt 2)⁻¹ : ℂ) • 1) * _)
    simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, channel_trace]
  simp only [hsMatrix, hsInner, htrace, pauli_orthogonal]
  split_ifs <;> norm_num


private lemma hsMatrix_sandwich_channel (B : QubitMatrix) (N : Channel) :
    hsMatrix (fun X => B * applyChannel N X * B) =
      hsMatrix (fun X => B * X * B) * hsMatrix (applyChannel N) := by
  exact hsMatrix_comp (congruenceLinear B) (channelLinear N) (channel_hermitian N)

private lemma hsMatrix_phi_channel (σ : QubitMatrix) (N : Channel) :
    hsMatrix (fun X => phi σ (applyChannel N X)) =
      hsMatrix (phi σ) * hsMatrix (applyChannel N) :=
  hsMatrix_sandwich_channel _ N

private theorem spinFlip_eq_adjugate (X : QubitMatrix) :
    spinFlip X = X.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinFlip, Matrix.adjugate_fin_two, Matrix.trace_fin_two]

private theorem sandwich_flip_sandwich (B X : QubitMatrix) :
    B * spinFlip (B * X * B) * B = (B.det ^ 2) • spinFlip X := by
  simp only [spinFlip_eq_adjugate, Matrix.adjugate_mul_distrib]
  calc
    B * (B.adjugate * (X.adjugate * B.adjugate)) * B =
        (B * B.adjugate) * X.adjugate * (B.adjugate * B) := by
      simp only [Matrix.mul_assoc]
    _ = (B.det ^ 2) • X.adjugate := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_smul, pow_two]

private theorem quarter_power_pd {σ : QubitMatrix} (hσ : σ.PosDef) :
    (CFC.rpow σ (-(1 / 4 : ℝ))).PosDef :=
  (hσ.isStrictlyPositive.rpow σ _).posDef

private theorem quarter_power_four {σ : QubitMatrix} (hσ : σ.PosDef) :
    let B := CFC.rpow σ (-(1 / 4 : ℝ))
    (B * B) * (B * B) * σ = 1 := by
  dsimp only
  have hm (a b : ℝ) : CFC.rpow σ a * CFC.rpow σ b = CFC.rpow σ (a + b) := by
    simpa only [CFC.rpow_eq_pow] using (CFC.rpow_add hσ.isUnit (x := a) (y := b)).symm
  simp only [hm]
  have hone : CFC.rpow σ (1 : ℝ) = σ := CFC.rpow_one σ hσ.posSemidef.nonneg
  conv_lhs => arg 2; rw [← hone]
  rw [hm]
  norm_num [CFC.rpow_eq_pow, CFC.rpow_zero σ hσ.posSemidef.nonneg]

private theorem trace_one_det_bound {σ : QubitMatrix} (hσ : σ.PosDef)
    (ht : σ.trace = 1) : 0 < σ.det.re ∧ σ.det.re ≤ 1 / 4 := by
  have hp : 0 < σ.det.re := (Complex.pos_iff.mp hσ.det_pos).1
  refine ⟨hp, ?_⟩
  have hs := hσ.isHermitian.trace_eq_sum_eigenvalues
  rw [ht] at hs
  have he : hσ.isHermitian.eigenvalues 0 + hσ.isHermitian.eigenvalues 1 = 1 := by
    simpa [Fin.sum_univ_two] using (congrArg Complex.re hs).symm
  have hd := hσ.isHermitian.det_eq_prod_eigenvalues
  have hd' : σ.det.re = hσ.isHermitian.eigenvalues 0 *
      hσ.isHermitian.eigenvalues 1 := by
    simpa [Fin.prod_univ_two] using congrArg Complex.re hd
  rw [hd']
  nlinarith [sq_nonneg (hσ.isHermitian.eigenvalues 0 - hσ.isHermitian.eigenvalues 1)]

private theorem quarter_determinant_bound {σ : QubitMatrix} (hσ : σ.PosDef)
    (ht : σ.trace = 1) : 2 ≤ (CFC.rpow σ (-(1 / 4 : ℝ))).det.re ^ 2 := by
  let B := CFC.rpow σ (-(1 / 4 : ℝ))
  have hB : B.PosDef := quarter_power_pd hσ
  have hrealB : (B.det.re : ℂ) = B.det :=
    (Complex.eq_re_of_ofReal_le hB.det_pos.le).symm
  have hrealσ : (σ.det.re : ℂ) = σ.det :=
    (Complex.eq_re_of_ofReal_le hσ.det_pos.le).symm
  have hd := congrArg Matrix.det (quarter_power_four hσ)
  change ((B * B) * (B * B) * σ).det = (1 : QubitMatrix).det at hd
  simp only [Matrix.det_mul, Matrix.det_one] at hd
  have hdc : ((B.det.re : ℂ) ^ 2) ^ 2 * (σ.det.re : ℂ) = 1 := by
    rw [hrealB, hrealσ]
    simpa only [pow_two] using hd
  have hd' : (B.det.re ^ 2) ^ 2 * σ.det.re = 1 := by
    exact_mod_cast hdc
  obtain ⟨hpos, hbound⟩ := trace_one_det_bound hσ ht
  have hBnonneg : 0 ≤ B.det.re ^ 2 := sq_nonneg _
  have hfour : 4 ≤ (B.det.re ^ 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg (B.det.re ^ 2))]
  dsimp only [B] at *
  nlinarith

private theorem quarter_sandwich_flip {σ : QubitMatrix} (hσ : σ.PosDef)
    (ht : σ.trace = 1) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ X : QubitMatrix,
      let B := CFC.rpow σ (-(1 / 4 : ℝ))
      B * spinFlip (B * X * B) * B = (c : ℂ) • spinFlip X := by
  let B := CFC.rpow σ (-(1 / 4 : ℝ))
  refine ⟨B.det.re ^ 2, quarter_determinant_bound hσ ht, ?_⟩
  intro X
  change B * spinFlip (B * X * B) * B = ((B.det.re ^ 2 : ℝ) : ℂ) • spinFlip X
  rw [sandwich_flip_sandwich]
  have hB : B.PosDef := quarter_power_pd hσ
  have hrealB : (B.det.re : ℂ) = B.det :=
    (Complex.eq_re_of_ofReal_le hB.det_pos.le).symm
  rw [Complex.ofReal_pow, hrealB]


open D5.S3.Quantum.Schatten

private theorem sum_sv_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    ∑ i, singularValuesSorted (Aᴴ * A) i ^ (t / 2) =
      ∑ i, singularValuesSorted A i ^ t := by
  rw [← sum_singularValues_rpow_eq_sum_sorted,
    ← sum_singularValues_rpow_eq_sum_sorted]
  let H := Aᴴ * A
  have hH : H.PosSemidef := posSemidef_conjTranspose_mul_self A
  let U := hH.isHermitian.eigenvectorUnitary
  let D := diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ))
  have hspec : H = U.val * D * U.valᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.isHermitian.spectral_theorem
  have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hdiag : Hᴴ * H = U.val *
      diagonal (fun i => ((hH.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
    calc
      _ = (U.val * D * U.valᴴ) * (U.val * D * U.valᴴ) := by
        rw [hH.isHermitian.eq, hspec]
      _ = U.val * D * (U.valᴴ * U.val) * D * U.valᴴ := by noncomm_ring
      _ = U.val * (D * D) * U.valᴴ := by rw [hU]; simp [Matrix.mul_assoc]
      _ = _ := by simp [D, diagonal_mul_diagonal, pow_two]
  let hG := isHermitian_mul_conjTranspose_self Hᴴ
  obtain ⟨σ, hσ⟩ := hG.eigenvalues_eq_of_unitary_similarity_diagonal
    (f := fun i => hH.isHermitian.eigenvalues i ^ (2 : ℕ)) U.property
    (by simpa only [conjTranspose_conjTranspose, RCLike.ofReal_eq_complex_ofReal] using hdiag)
  have hsv (i : Fin n) : singularValues H (σ i) = hH.isHermitian.eigenvalues i := by
    change Real.sqrt (hG.eigenvalues (σ i)) = _
    rw [show hG.eigenvalues (σ i) =
      hH.isHermitian.eigenvalues i ^ 2 from congrFun hσ i]
    exact Real.sqrt_sq (hH.eigenvalues_nonneg i)
  change ∑ i, singularValues H i ^ (t / 2) = ∑ i, singularValues A i ^ t
  rw [← σ.sum_comp (fun i => singularValues H i ^ (t / 2))]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsv]
  simp only [singularValues, conjTranspose_conjTranspose]
  change _ = (Real.sqrt (hH.isHermitian.eigenvalues i)) ^ t
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hH.eigenvalues_nonneg i)]
  congr 1
  ring


private theorem spin_weight_sum {n : ℕ} (J P M : Matrix (Fin n) (Fin n) ℂ)
    (hJ : J ∈ Matrix.unitaryGroup (Fin n) ℂ) (hPh : Pᴴ = P)
    (hcomm : M * J = J * M) (c : ℝ) (hc : 0 ≤ c)
    (hP : P * J * P = (c : ℂ) • J) (t : ℝ) (ht : 0 < t) :
    c ^ (t / 2) * ∑ i, singularValuesSorted M i ^ t ≤
      ∑ i, singularValuesSorted (P * M) i ^ t := by
  have hJJ : J * Jᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hJ
  have hprod : (P * M)ᴴ * (J * (P * M) * Jᴴ) = (c : ℂ) • (Mᴴ * M) := by
    calc
      _ = Mᴴ * (P * J * P) * M * Jᴴ := by
        rw [conjTranspose_mul, hPh]
        noncomm_ring
      _ = (c : ℂ) • (Mᴴ * (J * M) * Jᴴ) := by
        rw [hP]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (c : ℂ) • (Mᴴ * M * (J * Jᴴ)) := by
        rw [← hcomm]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJJ, Matrix.mul_one]
  have hsv1 (i : Fin (Fintype.card (Fin n))) :
      singularValuesSorted (P * M)ᴴ i = singularValuesSorted (P * M) i :=
    singularValuesSorted_conjTranspose (P * M) i
  have hsv2 (i : Fin (Fintype.card (Fin n))) :
      singularValuesSorted (J * (P * M) * Jᴴ) i =
        singularValuesSorted (P * M) i := by
    rw [← singularValuesSorted_conjTranspose (J * (P * M) * Jᴴ) i,
      conjTranspose_mul, conjTranspose_conjTranspose,
      singularValuesSorted_unitary_mul _ _ hJ,
      singularValuesSorted_conjTranspose, singularValuesSorted_unitary_mul _ _ hJ]
  have h := sum_rpow_singularValues_mul_le (P * M)ᴴ (J * (P * M) * Jᴴ)
    (by positivity : 0 < t / 2)
  rw [hprod] at h
  simp_rw [hsv1, hsv2, singularValuesSorted_smul_nonneg _ c hc] at h
  have hleft (i : Fin (Fintype.card (Fin n))) :
      (c * singularValuesSorted (Mᴴ * M) i) ^ (t / 2) =
        c ^ (t / 2) * singularValuesSorted (Mᴴ * M) i ^ (t / 2) :=
    Real.mul_rpow hc (singularValuesSorted_nonneg (Mᴴ * M) i)
  have hright (i : Fin (Fintype.card (Fin n))) :
      singularValuesSorted (P * M) i ^ (t / 2) *
        singularValuesSorted (P * M) i ^ (t / 2) =
          singularValuesSorted (P * M) i ^ t := by
    rw [← pow_two, ← Real.rpow_natCast,
      ← Real.rpow_mul (singularValuesSorted_nonneg (P * M) i)]
    congr 1
    ring
  simp_rw [hleft, hright] at h
  rw [← Finset.mul_sum, sum_sv_gram] at h
  exact h
private def extendBlock (T : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b)
    (fun i => Fin.cases 0 (fun j => T i j) b) a

private theorem extend_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    extendBlock A * extendBlock B = extendBlock (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [extendBlock, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem extend_star (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (extendBlock A)ᴴ = extendBlock Aᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [extendBlock, Matrix.conjTranspose_apply]

private theorem extend_one : extendBlock (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [extendBlock, Matrix.one_apply, eq_comm]

private theorem extend_diagonal (f : Fin 3 → ℂ) :
    extendBlock (diagonal f) = diagonal (Fin.cons 1 f) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [extendBlock, Matrix.diagonal_apply, eq_comm]

private theorem sum_singular_extend (T : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    (∑ i : Fin 4, singularValuesSorted (extendBlock T) i ^ t) =
      1 + ∑ i : Fin 3, singularValuesSorted T i ^ t := by
  classical
  let H := Tᴴ * T
  have hH : H.IsHermitian := isHermitian_conjTranspose_mul_self T
  let U := hH.eigenvectorUnitary
  have hU : (U : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.unitaryGroup _ _ := U.property
  have hu3 : (U : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  have hu4 : extendBlock U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (extendBlock U)ᴴ * extendBlock U = 1
    rw [extend_star, extend_mul, hu3, extend_one]
  have hgram : (extendBlock T)ᴴ * extendBlock T = extendBlock H := by
    rw [extend_star, extend_mul]
  have hdiag :
      diagonal (fun i : Fin 4 => (((Fin.cons 1 hH.eigenvalues : Fin 4 → ℝ) i) : ℂ)) =
        extendBlock (diagonal (fun i => (hH.eigenvalues i : ℂ))) := by
    rw [extend_diagonal]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hspectral :
      extendBlock H = extendBlock U *
        diagonal (fun i : Fin 4 => (((Fin.cons 1 hH.eigenvalues : Fin 4 → ℝ) i) : ℂ)) *
          (extendBlock U)ᴴ := by
    rw [hdiag, extend_star, extend_mul, extend_mul]
    exact congrArg extendBlock hH.spectral_theorem
  let h4 := isHermitian_mul_conjTranspose_self (extendBlock T)ᴴ
  obtain ⟨e, he⟩ := h4.eigenvalues_eq_of_unitary_similarity_diagonal
    (f := (Fin.cons 1 hH.eigenvalues : Fin 4 → ℝ)) hu4
    (by simpa only [conjTranspose_conjTranspose, hgram,
      RCLike.ofReal_eq_complex_ofReal] using hspectral)
  have hs4 := sum_singularValues_rpow_eq_sum_sorted (extendBlock T) t
  have hs3 := sum_singularValues_rpow_eq_sum_sorted T t
  change (∑ i : Fin 4, singularValues (extendBlock T) i ^ t) =
    ∑ i : Fin 4, singularValuesSorted (extendBlock T) i ^ t at hs4
  change (∑ i : Fin 3, singularValues T i ^ t) =
    ∑ i : Fin 3, singularValuesSorted T i ^ t at hs3
  rw [← hs4, ← hs3]
  calc
    (∑ i : Fin 4, singularValues (extendBlock T) i ^ t) =
        ∑ i : Fin 4, singularValues (extendBlock T) (e i) ^ t :=
      (e.sum_comp _).symm
    _ = ∑ i : Fin 4, Real.sqrt ((Fin.cons 1 hH.eigenvalues : Fin 4 → ℝ) i) ^ t := by
      apply Finset.sum_congr rfl
      intro i _
      change Real.sqrt (h4.eigenvalues (e i)) ^ t = _
      rw [show h4.eigenvalues (e i) = (Fin.cons 1 hH.eigenvalues : Fin 4 → ℝ) i from
        congrFun he i]
    _ = 1 + ∑ i : Fin 3, singularValues T i ^ t := by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Real.sqrt_one, Real.one_rpow]
      simp only [singularValues, conjTranspose_conjTranspose]
private theorem mixed_reference : ∃ τ : ReferenceState, stateMatrix τ = mixed := by
  have heq : mixed = (1 / 2 : ℝ) • (1 : QubitMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mixed]
  refine ⟨⟨⟨CStarMatrix.ofMatrix mixed, ?_, ?_⟩, ?_⟩, rfl⟩
  · rw [heq]
    change 0 ≤ (1 / 2 : ℝ) • (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)
    exact smul_nonneg (by norm_num) zero_le_one
  · change mixed.trace = 1
    norm_num [mixed]
  · change mixed.PosDef
    rw [heq]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)

private theorem mixed_rpow (p : ℝ) :
    statePower mixed p = (((1 / 2 : ℝ) ^ p : ℝ) : ℂ) • (1 : QubitMatrix) := by
  have hm : mixed = algebraMap NNReal QubitMatrix (1 / 2 : NNReal) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mixed, Algebra.algebraMap_eq_smul_one, NNReal.smul_def]
  rw [statePower, hm]
  have h := CFC.rpow_algebraMap (A := QubitMatrix) (x := (1 / 2 : NNReal)) (y := p)
  rw [← CFC.rpow_eq_pow] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.algebraMap_eq_smul_one, NNReal.smul_def, NNReal.coe_rpow]

private theorem phi_mixed (Y : QubitMatrix) :
    phi mixed Y = (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • Y := by
  have hp : ((1 / 2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ = (1 / 2 : ℝ) ^ ((-(1 / 4 : ℝ)) * 2) := by
        exact (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (-(1 / 4 : ℝ)) 2).symm
      _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
      _ = ((1 / 2 : ℝ)⁻¹) ^ (1 / 2 : ℝ) := Real.rpow_neg_eq_inv_rpow _ _
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
  have hc : (((1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ^ 2 =
      (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hp]
  simp only [phi, mixed_rpow, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, ← pow_two, hc]

private theorem hsMatrix_mixed (N : Channel) :
    hsMatrix (fun Y => phi mixed (applyChannel N Y)) =
      (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • hsMatrix (applyChannel N) := by
  ext a b
  simp only [hsMatrix, phi_mixed, hsInner, Matrix.mul_smul, Matrix.trace_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem powerSum_mixed (N : Channel) (t : ℝ) :
    powerSum N mixed t = (2 : ℝ) ^ (t / 2) *
      ∑ a : Fin 4, (singularValuesSorted (hsMatrix (applyChannel N)) a) ^ t := by
  unfold powerSum weightedSingular
  rw [hsMatrix_mixed]
  simp_rw [D5.S3.Quantum.Schatten.singularValuesSorted_smul_nonneg _ _
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  simp_rw [Real.mul_rpow
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    (singularValuesSorted_nonneg _ _), ← Real.rpow_mul
      (by norm_num : (0 : ℝ) ≤ 2)]
  have he : (1 / 2 : ℝ) * t = t / 2 := by ring
  rw [he, Finset.mul_sum]

private theorem ordinary_power_sum (N : Channel) (t : ℝ) :
    (∑ a : Fin 4, (ordinarySingular N a) ^ t) =
      1 + (ordinarySingular N 1) ^ t + (ordinarySingular N 2) ^ t +
        (ordinarySingular N 3) ^ t := by
  simp [Fin.sum_univ_four, ordinarySingular]

private theorem ordinary_power_sum_pos (N : Channel) (t : ℝ) :
    0 < ∑ a : Fin 4, (ordinarySingular N a) ^ t := by
  rw [ordinary_power_sum]
  have hn (i : Fin 3) : 0 ≤ (blochSingular N i) ^ t :=
    Real.rpow_nonneg (singularValuesSorted_nonneg _ _) _
  simp only [ordinarySingular, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_zero]
  linarith [hn 0, hn 1, hn 2]

private theorem scaled_log_eq (N : Channel) (t : ℝ) :
    log2 ((2 : ℝ) ^ (t / 2) * ∑ a : Fin 4, (ordinarySingular N a) ^ t) =
      ((t / 2 : ℝ) : EReal) + log2 (1 + (ordinarySingular N 1) ^ t +
        (ordinarySingular N 2) ^ t + (ordinarySingular N 3) ^ t) := by
  have hs := ordinary_power_sum_pos N t
  have hp : 0 < (2 : ℝ) ^ (t / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < 1 + (ordinarySingular N 1) ^ t +
      (ordinarySingular N 2) ^ t + (ordinarySingular N 3) ^ t := by
    rwa [ordinary_power_sum] at hs
  simp only [log2, ite_eq_left (mul_pos hp hs), ite_eq_left hb]
  rw [Real.logb_mul hp.ne' hs.ne',
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
    ordinary_power_sum, EReal.coe_add]

private theorem scaledInf_eq_shiftedInf (N : Channel) :
    scaledInf N = shiftedInf N := by
  unfold scaledInf shiftedInf
  apply iInf_congr
  intro t
  apply iInf_congr
  intro _
  exact scaled_log_eq N t

private theorem log2_mono {x y : ℝ} (hxy : x ≤ y) :
    log2 x ≤ log2 y := by
  by_cases hx : 0 < x
  · have hy := hx.trans_le hxy
    simp only [log2, ite_eq_left hx, ite_eq_left hy, EReal.coe_le_coe_iff]
    exact Real.logb_le_logb_of_le (by norm_num) hx hxy
  · simp only [log2, ite_eq_right hx]
    exact bot_le

private theorem infimum_assembly (N : Channel)
    (hpoint : ∀ (σ : ReferenceState) (t : ℝ), 0 < t →
      powerSum N mixed t ≤ powerSum N (stateMatrix σ) t)
    (τ : ReferenceState) (hτ : stateMatrix τ = mixed) :
    jointInf N = stateInf N mixed := by
  apply le_antisymm
  · exact (iInf_le (fun σ : ReferenceState => stateInf N (stateMatrix σ)) τ).trans_eq
      (congrArg (stateInf N) hτ)
  · apply le_iInf
    intro σ
    unfold stateInf
    apply iInf_mono
    intro t
    apply iInf_mono
    intro ht
    exact log2_mono (hpoint σ t ht)

private theorem phi_spin_phi {σ : QubitMatrix} (hσ : σ.PosDef)
    (ht : σ.trace = 1) :
    ∃ c : ℝ, 2 ≤ c ∧
      hsMatrix (phi σ) * spinMatrix * hsMatrix (phi σ) = (c : ℂ) • spinMatrix := by
  obtain ⟨c, hc, hflip⟩ := quarter_sandwich_flip hσ ht
  let B := statePower σ (-(1 / 4 : ℝ))
  let f := congruenceLinear B
  have hB : B.IsHermitian := (quarter_power_pd hσ).isHermitian
  have hf (X : QubitMatrix) (hX : X.IsHermitian) : (f X).IsHermitian :=
    congruence_hermitian B hB X hX
  have hmap : (fun X => ((f.comp spinLinear).comp f) X) =
      (fun X => (c : ℂ) • spinFlip X) := by
    funext X
    change B * spinFlip (B * X * B) * B = (c : ℂ) • spinFlip X
    exact hflip X
  have hcomp : hsMatrix ((f.comp spinLinear).comp f) =
      hsMatrix f * hsMatrix spinLinear * hsMatrix f := by
    rw [hsMatrix_comp (f.comp spinLinear) f hf,
      hsMatrix_comp f spinLinear spin_hermitian]
  refine ⟨c, hc, ?_⟩
  calc
    hsMatrix (phi σ) * spinMatrix * hsMatrix (phi σ) =
        hsMatrix f * hsMatrix spinLinear * hsMatrix f := by
      rw [show hsMatrix spinLinear = spinMatrix from hsMatrix_spinFlip]
      rfl
    _ = hsMatrix ((f.comp spinLinear).comp f) := hcomp.symm
    _ = hsMatrix (fun X => (c : ℂ) • spinFlip X) := congrArg hsMatrix hmap
    _ = (c : ℂ) • spinMatrix := by
      rw [hsMatrix_smul_real, hsMatrix_spinFlip]
private theorem hsMatrix_channel_extend (N : Channel) (hN : IsUnital N) :
    hsMatrix (applyChannel N) =
      extendBlock (fun a b : Fin 3 => (blochMatrix N a b : ℂ)) := by
  ext a b
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · simpa [extendBlock] using hsMatrix_channel_first_row N 0
    · have hb : (0 : Fin 4) ≠ b.succ := (Fin.succ_ne_zero b).symm
      simpa [extendBlock, hb] using hsMatrix_channel_first_row N b.succ
  · refine Fin.cases ?_ (fun b => ?_) b
    · simpa [extendBlock] using hsMatrix_channel_first_column N hN a.succ
    · simp only [extendBlock, Fin.cases_succ, blochMatrix, hsMatrix, Complex.ofReal_re]

private theorem channel_singular_sum (N : Channel) (hN : IsUnital N) (t : ℝ) :
    (∑ a : Fin 4, singularValuesSorted (hsMatrix (applyChannel N)) a ^ t) =
      ∑ a : Fin 4, (ordinarySingular N a) ^ t := by
  rw [hsMatrix_channel_extend N hN, sum_singular_extend]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, ordinarySingular,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.one_rpow,
    blochSingular]
  ring

private theorem powerSum_mixed_ordinary (N : Channel) (hN : IsUnital N) (t : ℝ) :
    powerSum N mixed t = (2 : ℝ) ^ (t / 2) *
      ∑ a : Fin 4, (ordinarySingular N a) ^ t := by
  rw [powerSum_mixed, channel_singular_sum N hN]

private theorem stateInf_mixed_eq_scaled (N : Channel) (hN : IsUnital N) :
    stateInf N mixed = scaledInf N := by
  unfold stateInf scaledInf
  apply iInf_congr
  intro t
  apply iInf_congr
  intro _
  rw [powerSum_mixed_ordinary N hN]

private theorem spinMatrix_selfadjoint : spinMatrixᴴ = spinMatrix := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinMatrix, Matrix.conjTranspose_apply]

private theorem spinMatrix_unitary : spinMatrix ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change spinMatrixᴴ * spinMatrix = 1
  rw [spinMatrix_selfadjoint]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spinMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private theorem weighted_matrix (N : Channel) (σ : ReferenceState) :
    hsMatrix (fun Y => phi (stateMatrix σ) (applyChannel N Y)) =
      hsMatrix (phi (stateMatrix σ)) * hsMatrix (applyChannel N) :=
  hsMatrix_phi_channel (stateMatrix σ) N

private theorem powerSum_mixed_le (N : Channel) (hN : IsUnital N)
    (σ : ReferenceState) (t : ℝ) (ht : 0 < t) :
    powerSum N mixed t ≤ powerSum N (stateMatrix σ) t := by
  obtain ⟨c, hc, hP⟩ := phi_spin_phi σ.2 σ.1.2.2
  let M := hsMatrix (applyChannel N)
  let P := hsMatrix (phi (stateMatrix σ))
  have hPh : Pᴴ = P := hsMatrix_congruence_hermitian
    (statePower (stateMatrix σ) (-(1 / 4 : ℝ)))
  have hs := spin_weight_sum spinMatrix P M spinMatrix_unitary
    hPh (hsMatrix_channel_commutes N hN) c
    (le_trans (by norm_num) hc) hP t ht
  have hscale : (2 : ℝ) ^ (t / 2) ≤ c ^ (t / 2) :=
    Real.rpow_le_rpow (by norm_num) hc (by positivity)
  calc
    powerSum N mixed t = (2 : ℝ) ^ (t / 2) *
        ∑ a : Fin 4, singularValuesSorted M a ^ t := powerSum_mixed N t
    _ ≤ c ^ (t / 2) * ∑ a : Fin 4, singularValuesSorted M a ^ t :=
      mul_le_mul_of_nonneg_right hscale
        (Finset.sum_nonneg (fun a _ =>
          Real.rpow_nonneg (singularValuesSorted_nonneg M a) t))
    _ ≤ ∑ a : Fin 4, singularValuesSorted (P * M) a ^ t := hs
    _ = powerSum N (stateMatrix σ) t := by
      unfold powerSum weightedSingular
      rw [weighted_matrix]

/-- The maximally mixed reference state attains the full reference-state infimum. -/
theorem result : claim := by
  intro N hN
  obtain ⟨τ, hτ⟩ := mixed_reference
  exact ⟨infimum_assembly N (powerSum_mixed_le N hN) τ hτ,
    stateInf_mixed_eq_scaled N hN, scaledInf_eq_shiftedInf N⟩

end D5.S3.QuantumChannels.SinghUnitalQubitEllipsoidOptimality
