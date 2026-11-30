/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/Qubit
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/Qubit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact stochastic readout and response of independently mixed qubit PVMs. -/

import D5.S3.Quantum.Measurement.Bloch.QubitBloch
import D5.S3.Quantum.Foundation.FiniteStateChannel
import D5.S3.Weil.ZetaLinear.RankTrace
import D5.S3.Quantum.Information.ActualPureQubitGeometry
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Sharp qubit branches, local classical readout and the joint Born probability. -/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker InnerProductSpace
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B B_formula_core scalarB)
open D5.S3.Quantum.Foundation.FiniteStateChannel (DensityState)

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev Bloch := EuclideanSpace ℝ (Fin 3)
abbrev QubitPair := Fin 2 × Fin 2

/-- The two outcomes of a sharp qubit measurement along an antipodal axis. -/
def projector (m : Bloch) (b : Bool) : Qubit :=
  (1 / 2 : ℂ) • scalarB 1 (if b then m else -m)

private theorem bloch_neg (m : Bloch) : B (-m) = -B m := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring

private theorem bloch_hermitian (m : Bloch) : (B m).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring

private theorem bloch_sq (m : Bloch) : B m * B m = (‖m‖ ^ 2 : ℝ) • (1 : Qubit) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [B_formula_core, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- The branch formula gives complementary Hermitian idempotents. -/
theorem projector_pair (m : Bloch) (hm : ‖m‖ = 1) :
    (∀ b, (projector m b).IsHermitian ∧ projector m b * projector m b = projector m b) ∧
      projector m false + projector m true = 1 := by
  have hsq : B m * B m = 1 := by rw [bloch_sq, hm]; simp
  have formTrue : projector m true = (1 / 2 : ℂ) • (1 + B m) := by simp [projector, scalarB]
  have formFalse : projector m false = (1 / 2 : ℂ) • (1 - B m) := by
    simp [projector, scalarB, bloch_neg, sub_eq_add_neg]
  constructor
  · intro b
    cases b
    · rw [formFalse]
      refine ⟨(Matrix.isHermitian_one.sub (bloch_hermitian m)).smul
        (by norm_num : star (1 / 2 : ℂ) = 1 / 2), ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, one_mul,
        one_mul, mul_one, hsq]
      module
    · rw [formTrue]
      refine ⟨(Matrix.isHermitian_one.add (bloch_hermitian m)).smul
        (by norm_num : star (1 / 2 : ℂ) = 1 / 2), ?_⟩
      rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, one_mul,
        one_mul, mul_one, hsq]
      module
  · rw [formFalse, formTrue]
    module

variable {Ω : Type*} [Fintype Ω]

/-- A finite local mixture of sharp qubit measurements and stochastic outcome maps.
The trivial qubit PVM is represented by using the same output law for both outcomes. -/
def Simulable (A : Ω → Qubit) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (m : Fin r → Bloch) (p : Fin r → Bool → Ω → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖m j‖ = 1) ∧
    (∀ j b s, 0 ≤ p j b s) ∧ (∀ j b, ∑ s, p j b s = 1) ∧
    ∀ s, A s = ∑ j, ∑ b, (w j * p j b s : ℝ) • projector (m j) b


private theorem projection_trace (P : Qubit) (hp : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have hidem : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
    rw [← Matrix.mulVecLin_mul, hp]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))] at ht
  change (LinearMap.toMatrix' (Matrix.toLin' P)).trace = (P.rank : ℂ) at ht
  rwa [LinearMap.toMatrix'_toLin'] at ht

private theorem rankOne_projector (P : Qubit) (hH : P.IsHermitian) (hP : P * P = P)
    (htr : P.trace = 1) : ∃ m : Bloch, ‖m‖ = 1 ∧ P = projector m true := by
  have h := D5.S3.Quantum.Information.ActualPureQubitCostInfimum.bloch_geometry_of_isHermitian P hH
  refine ⟨_, h.2 htr hP, ?_⟩
  rw [htr] at h
  conv_lhs => rw [h.1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D5.S3.Quantum.Information.ActualPureQubitCostInfimum.blochMatrix,
      projector, scalarB, B_formula_core, Matrix.one_apply, Matrix.smul_apply] <;> ring

private theorem pvm_postprocessing {ι : Type*} [Fintype ι]
    (P : ι → Qubit) (hP : ∀ i, (P i).IsHermitian ∧ P i * P i = P i)
    (hs : ∑ i, P i = 1) (p : ι → Ω → ℝ) :
    ∃ (m : Bloch) (pick : Bool → ι), ‖m‖ = 1 ∧
      ∀ s, (∑ i, p i s • P i) = ∑ b, p (pick b) s • projector m b := by
  classical
  let r (i : ι) := (P i).rank
  have tr (i : ι) : (P i).trace = (r i : ℂ) := projection_trace _ (hP i).2
  have hsum : ∑ i, r i = 2 := by
    have ht := congrArg Matrix.trace hs
    simp only [Matrix.trace_sum, tr, ← Nat.cast_sum, Matrix.trace_one, Fintype.card_fin] at ht
    exact_mod_cast ht
  have hzero (i : ι) (hi : r i = 0) : P i = 0 := by
    have hpos : (P i).PosSemidef := by
      simpa only [(hP i).1.eq, (hP i).2] using Matrix.posSemidef_conjTranspose_mul_self (P i)
    apply hpos.trace_eq_zero_iff.mp
    simp [tr, hi]
  have hchoose : ∃ i, r i ≠ 0 := by
    by_contra! hz
    simp [hz] at hsum
  obtain ⟨i, hi⟩ := hchoose
  have hrle : r i ≤ 2 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (r j)) (Finset.mem_univ i)
  have hrem : (∑ j ∈ Finset.univ.erase i, r j) + r i = 2 :=
    (Finset.sum_erase_add _ r (Finset.mem_univ i)).trans hsum
  by_cases htwo : r i = 2
  · have hr0 : ∑ j ∈ Finset.univ.erase i, r j = 0 := by omega
    have hothers (j : ι) (hji : j ≠ i) : P j = 0 := by
      apply hzero
      have hle := Finset.single_le_sum (f := r) (fun k _ => Nat.zero_le (r k))
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      omega
    have hone : P i = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hj => hothers j hj) (by simp)] at hs
      exact hs
    let m : Bloch := WithLp.toLp 2 ![1, 0, 0]
    have hm : ‖m‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      norm_num [m, Fin.sum_univ_three]
    refine ⟨m, fun _ => i, hm, fun s => ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hothers j hj, smul_zero]) (by simp),
      hone, Fintype.sum_bool, ← smul_add, add_comm, (projector_pair _ hm).2]
  · have hone : r i = 1 := by omega
    have hr1 : ∑ j ∈ Finset.univ.erase i, r j = 1 := by omega
    have hj : ∃ j ∈ Finset.univ.erase i, r j ≠ 0 := by
      by_contra! h
      have hz := Finset.sum_eq_zero h
      omega
    obtain ⟨j, hj, hrj⟩ := hj
    have hji := (Finset.mem_erase.mp hj).1
    have hrem' : (∑ k ∈ (Finset.univ.erase i).erase j, r k) + r j = 1 :=
      (Finset.sum_erase_add _ r hj).trans hr1
    have hrj1 : r j = 1 := by omega
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, r k = 0 := by omega
    have hothers (k : ι) (hk : k ∈ (Finset.univ.erase i).erase j) : P k = 0 := by
      apply hzero
      have hle := Finset.single_le_sum (f := r) (fun z _ => Nat.zero_le (r z)) hk
      omega
    have sum_pair (f : ι → Qubit)
        (hf : ∀ k ∈ (Finset.univ.erase i).erase j, f k = 0) :
        ∑ k, f k = f j + f i := by
      rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), ← Finset.sum_erase_add _ f hj,
        Finset.sum_eq_zero hf, zero_add]
    obtain ⟨m, hm, hproj⟩ := rankOne_projector (P i) (hP i).1 (hP i).2 (by simp [tr, hone])
    have hc : P j = projector m false := by
      have hp : P j + P i = (1 : Qubit) := by
        rw [← sum_pair P hothers]
        exact hs
      rw [hproj] at hp
      exact add_right_cancel (hp.trans (projector_pair m hm).2.symm)
    refine ⟨m, fun b => if b then i else j, hm, fun s => ?_⟩
    have he := sum_pair (fun k => p k s • P k)
      (fun k hk => by rw [hothers k hk, smul_zero])
    rw [he, hc, hproj, Fintype.sum_bool]
    simp [add_comm]

/-- Finite PVM mixtures in the matrix formulation of Definition II.1. -/
def GeneralSimulable (A : Ω → Qubit) : Prop :=
  ∃ (r n : ℕ) (w : Fin r → ℝ) (P : Fin r → Fin n → Qubit)
    (p : Fin r → Fin n → Ω → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
    (∀ j i, (P j i).IsHermitian ∧ P j i * P j i = P j i) ∧
    (∀ j, ∑ i, P j i = 1) ∧ (∀ j i s, 0 ≤ p j i s) ∧
    (∀ j i, ∑ s, p j i s = 1) ∧
    ∀ s, A s = ∑ j, ∑ i, (w j * p j i s : ℝ) • P j i

/-- Binary antipodal branches give the entire finite projective-simulable class. -/
theorem simulable_iff_general (A : Ω → Qubit) : Simulable A ↔ GeneralSimulable A := by
  classical
  constructor
  · rintro ⟨r,w,m,p,hw,hs,hm,hp,hps,hA⟩
    let e : Fin 2 ≃ Bool := ((Fintype.equivFin Bool).symm : Fin 2 ≃ Bool)
    refine ⟨r,2,w,fun j i => projector (m j) (e i), fun j i => p j (e i),
      hw,hs,fun j i => (projector_pair _ (hm j)).1 _,?_,fun j i => hp j (e i),
      fun j i => hps j (e i),?_⟩
    · intro j
      rw [e.sum_comp, Fintype.sum_bool, add_comm]
      exact (projector_pair _ (hm j)).2
    · intro s
      have he (j : Fin r) :
          ∑ i : Fin 2, (w j * p j (e i) s : ℝ) • projector (m j) (e i) =
            ∑ b : Bool, (w j * p j b s : ℝ) • projector (m j) b :=
        e.sum_comp (fun b => (w j * p j b s : ℝ) • projector (m j) b)
      simp only [he, hA]
  · rintro ⟨r,n,w,P,p,hw,hs,hP,hPs,hp,hps,hA⟩
    choose m pick hm he using fun j => pvm_postprocessing (P j) (hP j) (hPs j) (p j)
    refine ⟨r,w,m,fun j b => p j (pick j b),hw,hs,hm,
      fun j b => hp j (pick j b),fun j b => hps j (pick j b),?_⟩
    intro s
    simp only [hA, mul_smul, ← Finset.smul_sum, he]

/-- Born probability of local effects on the given joint density state. -/
def joint (ρ : DensityState QubitPair) (A C : Qubit) : ℝ :=
  (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * (A ⊗ₖ C))).re

/-- Two independently mixed local measurements of one joint density state. -/
def Realizable (P : Ω → Ω → ℝ) : Prop :=
  ∃ (ρ : DensityState QubitPair) (A C : Ω → Qubit),
    GeneralSimulable A ∧ GeneralSimulable C ∧ ∀ s t, joint ρ (A s) (C t) = P s t

/-- Real linearity of the shared Pauli coordinates. -/
def blochLinear : Bloch →ₗ[ℝ] Qubit where
  toFun := B
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B_formula_core] <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B_formula_core, Matrix.smul_apply, Complex.real_smul] <;> ring

/-- The real expectation on the existing two-qubit density carrier. -/
def expectation (ρ : DensityState QubitPair) : Matrix QubitPair QubitPair ℂ →ₗ[ℝ] ℝ where
  toFun X := (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * X)).re
  map_add' X Y := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

private theorem expectation_one (ρ : DensityState QubitPair) : expectation ρ 1 = 1 := by
  change (Matrix.trace (CStarMatrix.ofMatrix.symm ρ.val * 1)).re = 1
  rw [Matrix.mul_one]
  exact congrArg Complex.re ρ.trace_eq_one

private theorem expectation_square (ρ : DensityState QubitPair)
    {X : Matrix QubitPair QubitPair ℂ} (hX : X.IsHermitian) :
    0 ≤ expectation ρ (X * X) := by
  have hρ : (CStarMatrix.ofMatrix.symm ρ.val).PosSemidef :=
    (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.nonnegative).posSemidef
  have h : (X * X).PosSemidef := by
    simpa only [hX.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  exact RHLinalg.trace_mul_nonneg_of_posSemidef hρ h

/-- A centered Pauli covariance in an arbitrary two-qubit state is contractive. -/
theorem centered_pauli_bound (ρ : DensityState QubitPair) (u w : Bloch) :
    |joint ρ (B u) (B w) - joint ρ (B u) 1 * joint ρ 1 (B w)| ≤ ‖u‖ * ‖w‖ := by
  let U := B u ⊗ₖ (1 : Qubit)
  let W := (1 : Qubit) ⊗ₖ B w
  let E := expectation ρ
  let f := E U
  let g := E W
  let X := U - f • (1 : Matrix QubitPair QubitPair ℂ)
  let Y := W - g • (1 : Matrix QubitPair QubitPair ℂ)
  have hU : U.IsHermitian := by
    change (B u ⊗ₖ (1 : Qubit))ᴴ = _
    simp [U, Matrix.conjTranspose_kronecker, (bloch_hermitian u).eq]
  have hW : W.IsHermitian := by
    change ((1 : Qubit) ⊗ₖ B w)ᴴ = _
    simp [W, Matrix.conjTranspose_kronecker, (bloch_hermitian w).eq]
  have hX : X.IsHermitian := hU.sub (Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint f))
  have hY : Y.IsHermitian := hW.sub (Matrix.isHermitian_one.smul (by rfl : IsSelfAdjoint g))
  have hUW : U * W = B u ⊗ₖ B w := by
    simp [U, W, ← Matrix.mul_kronecker_mul]
  have hWU : W * U = U * W := by
    rw [hUW]
    simp [W, U, ← Matrix.mul_kronecker_mul]
  have hUU : U * U = (‖u‖ ^ 2 : ℝ) • (1 : Matrix QubitPair QubitPair ℂ) := by
    simp [U, ← Matrix.mul_kronecker_mul, bloch_sq, Matrix.smul_kronecker]
  have hWW : W * W = (‖w‖ ^ 2 : ℝ) • (1 : Matrix QubitPair QubitPair ℂ) := by
    simp [W, ← Matrix.mul_kronecker_mul, bloch_sq, Matrix.kronecker_smul]
  have eOne : E 1 = 1 := expectation_one ρ
  have hxx : E (X * X) = ‖u‖ ^ 2 - f ^ 2 := by
    simp [X, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hUU, eOne, f]
    ring
  have hyy : E (Y * Y) = ‖w‖ ^ 2 - g ^ 2 := by
    simp [Y, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hWW, eOne, g]
    ring
  have hxy : E (X * Y) = E (U * W) - f * g := by
    simp [X, Y, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, eOne, f, g]
  have hyx : E (Y * X) = E (X * Y) := by
    simp [X, Y, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hWU, eOne, f, g]
    ring
  have hab : E (X * Y) ^ 2 ≤ E (X * X) * E (Y * Y) := by
    have h (t : ℝ) :
        0 ≤ E (X * X) * (t*t) + (2 * E (X * Y)) * t + E (Y * Y) := by
      have ht := expectation_square ρ ((hX.smul (by rfl : IsSelfAdjoint t)).add hY)
      change 0 ≤ E ((t • X + Y) * (t • X + Y)) at ht
      simp [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hyx] at ht
      linarith
    have hd := discrim_le_zero h
    unfold discrim at hd
    nlinarith only [hd]
  have hyy0 := expectation_square ρ hY
  change 0 ≤ E (Y * Y) at hyy0
  have hh : (E (X * Y)) ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
    calc
      _ ≤ E (X * X) * E (Y * Y) := hab
      _ ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul (by rw [hxx]; nlinarith only [sq_nonneg f])
          (by rw [hyy]; nlinarith only [sq_nonneg g]) hyy0 (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs]
  rw [hxy, hUW] at hh
  exact hh

end D5.S3.Quantum.Measurement.ProjectiveSimulation
