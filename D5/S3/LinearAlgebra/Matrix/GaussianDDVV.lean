/- GID: D5/S3/LinearAlgebra/Matrix/GaussianDDVV
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/GaussianDDVV
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Gaussian DDVV quotient expectation in raw Frobenius coordinates. -/

import D5.S3.LinearAlgebra.Matrix.HermitianFrobeniusBasis
import D5.S3.MeasureTheory.GaussianAlternatingQuotient
import Mathlib.Analysis.Quaternion

/-! Ge–Li–Tang–Zhou, A survey on the DDVV-type inequalities,
arXiv:2402.01085v1, Question 4.1. The ensemble is the independent,
equal-positive-scale Gaussian on the whole real self-adjoint space. -/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Quaternion

namespace D5.S3.LinearAlgebra.Matrix.GaussianDDVV

open HermitianCommutatorEnergy HermitianCommutatorCount HermitianFrobeniusBasis
open D5.S3.MeasureTheory.GaussianAlternatingQuotient

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- The standard Gaussian joint coordinate law in the canonical real Euclidean space. -/
def gaussianCoordinates (I : Type*) [Fintype I] : Measure (EuclideanSpace ℝ I) :=
  stdGaussian (EuclideanSpace ℝ I)

local instance : StarModule ℝ ℍ[ℝ] where
  star_smul r q := by rw [Quaternion.star_smul, star_trivial r]

variable {α ρ κ A : Type*} [Fintype α] [LinearOrder α] [Nonempty α]
  [Fintype ρ] [Nonempty ρ] [Fintype κ]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A]
  [NormedStarGroup A] [InnerProductSpaceable A]

local instance : InnerProductSpace ℝ A :=
  InnerProductSpace.ofNorm ℝ (E := A) (InnerProductSpaceable.parallelogram_identity)

/-- The paper's quotient with the raw Frobenius norm. In Lean division
at the zero sample evaluates to zero. -/
def ddvv (B : ρ → Matrix α α A) : ℝ :=
  (∑ r, ∑ s, ‖B r * B s - B s * B r‖^2) / (∑ r, ‖B r‖^2)^2

/-- Assemble independent Gaussian matrices from the diagonal and upper-triangular
coordinates. The law of z is the standard Gaussian on the entire product. -/
def sample (q : κ → A) (z : EuclideanSpace ℝ (ρ × UnitIndex α κ)) (r : ρ) :
    Matrix α α A :=
  ∑ a, z (r,a) • matrixUnit q a

omit [Nonempty α] [Fintype ρ] [Nonempty ρ] in
private theorem sample_basis (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x)
    (z : EuclideanSpace ℝ (ρ × UnitIndex α κ)) (r : ρ) :
    sample b z r = unpack (assemble (basis b hreal) z r).val := by
  classical
  ext i j
  rw [sample, Matrix.sum_apply]
  change _ = ((((∑ a, z (r,a) • basis b hreal a : hermitian α A) : MatSpace α A)).ofLp i).ofLp j
  rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  change (z (r,a) • matrixUnit b a) i j = z (r,a) • ((basis b hreal a : hermitian α A).val i j)
  rw [← unpack_basis b hreal a]
  rfl

private theorem quotient_eq (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x)
    (z : EuclideanSpace ℝ (ρ × UnitIndex α κ)) :
    ddvv (sample b z) = quotient (basis b hreal) HermitianFrobeniusBasis.commutator z := by
  simp_rw [ddvv, quotient, sample_basis b hreal, commutator_norm, unpack_norm]

private theorem expectation_general (b : OrthonormalBasis κ ℝ A)
    (hreal : ∀ x : A, star x = x → ∃ c : ℝ, c • (1 : A) = x)
    (hpair : ∀ u v : κ, u ≠ v →
      ‖b u * star (b v) - b v * star (b u)‖^2 +
      ‖star (b u) * b v - star (b v) * b u‖^2 = 8)
    (σ : ℝ) (hσ : 0 < σ) :
    (∫ z : EuclideanSpace ℝ (ρ × UnitIndex α κ), ddvv (sample b (σ • z)) ∂gaussianCoordinates _) =
      let n : ℝ := Fintype.card α
      let m : ℝ := Fintype.card ρ
      let β : ℝ := Fintype.card κ
      let d : ℝ := Fintype.card (UnitIndex α κ)
      β * n * (m - 1) * (d - 1) / (d * (m * d + 2)) := by
  classical
  let : Nonempty (UnitIndex α κ) := ⟨.inl (Classical.choice inferInstance)⟩
  simp_rw [quotient_eq b hreal]
  have halt (x : hermitian α A) : HermitianFrobeniusBasis.commutator x x = 0 := by
    ext i j
    simp [HermitianFrobeniusBasis.commutator, pack]
  have hE := expectation (ρ := ρ) (ι := UnitIndex α κ)
    (V := hermitian α A) (W := MatSpace α A) (basis b hreal)
    HermitianFrobeniusBasis.commutator halt σ hσ
  have hE' : (∫ z : EuclideanSpace ℝ (ρ × UnitIndex α κ),
      quotient (basis b hreal) HermitianFrobeniusBasis.commutator (σ • z) ∂gaussianCoordinates _) =
      (Fintype.card ρ : ℝ) * (Fintype.card ρ - 1) *
        (∑ i, ∑ j, ‖HermitianFrobeniusBasis.commutator (basis b hreal i) (basis b hreal j)‖^2) /
        ((Fintype.card (ρ × UnitIndex α κ) : ℝ) * (Fintype.card (ρ × UnitIndex α κ) + 2)) := hE
  rw [hE']
  simp_rw [commutator_norm, unpack_basis b hreal]
  rw [tensor_energy b (fun u => b.norm_eq_one u) hpair]
  simp only [Fintype.card_prod, Nat.cast_mul]
  have hm : (Fintype.card ρ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (Fintype.card (UnitIndex α κ) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hm, hd]
  <;> ring

/-- The scalar coordinate basis of the real ensemble. -/
def realBasis : OrthonormalBasis (Fin 1) ℝ ℝ :=
  OrthonormalBasis.mk (v := fun _ => (1 : ℝ))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      rw [Subsingleton.elim j i, ite_eq_left rfl, real_inner_self_eq_norm_sq]
      norm_num)
    (by
      intro x _
      have h : (1 : ℝ) ∈ Submodule.span ℝ (Set.range (fun _ : Fin 1 => (1 : ℝ))) :=
        Submodule.subset_span ⟨0, rfl⟩
      simpa using Submodule.smul_mem _ x h)

private def basisFromRepr (e : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    OrthonormalBasis κ ℝ A := OrthonormalBasis.ofRepr e

/-- The scalar coordinate basis of the complex ensemble. -/
def complexBasis := basisFromRepr (A := ℂ) (κ := Fin 2) Complex.orthonormalBasisOneI.repr

/-- The scalar coordinate basis of the quaternionic ensemble. -/
def quaternionBasis := basisFromRepr (A := ℍ[ℝ]) (κ := Fin 4) Quaternion.linearIsometryEquivTuple

private theorem realBasis_apply (i : Fin 1) : realBasis i = 1 := by
  simp [realBasis]

private theorem complexBasis_apply (i : Fin 2) : complexBasis i = ![1, Complex.I] i := by
  fin_cases i <;> norm_num [complexBasis, basisFromRepr, OrthonormalBasis.coe_ofRepr,
    Complex.orthonormalBasisOneI_repr_symm_apply, EuclideanSpace.basisFun_apply]

private theorem quaternionBasis_apply (i : Fin 4) :
    quaternionBasis i = ![1, (⟨0,1,0,0⟩ : ℍ[ℝ]), ⟨0,0,1,0⟩, ⟨0,0,0,1⟩] i := by
  fin_cases i <;> ext <;> norm_num [quaternionBasis, basisFromRepr, OrthonormalBasis.coe_ofRepr,
    EuclideanSpace.basisFun_apply, Quaternion.linearIsometryEquivTuple_symm_apply]

private theorem real_diagonal (x : ℝ) (_ : star x = x) : ∃ c : ℝ, c • (1 : ℝ) = x :=
  ⟨x, by simp⟩

private theorem complex_diagonal (x : ℂ) (hx : star x = x) :
    ∃ c : ℝ, c • (1 : ℂ) = x := by
  refine ⟨x.re, ?_⟩
  have h := congrArg Complex.im hx
  simp at h
  apply Complex.ext <;> simp
  linarith

private theorem quaternion_diagonal (x : ℍ[ℝ]) (hx : star x = x) :
    ∃ c : ℝ, c • (1 : ℍ[ℝ]) = x := by
  refine ⟨x.re, ?_⟩
  rw [Quaternion.star_eq_self] at hx
  rw [Algebra.smul_def, mul_one]
  exact hx.symm

private theorem real_pair (u v : Fin 1) (h : u ≠ v) :
    ‖realBasis u * star (realBasis v) - realBasis v * star (realBasis u)‖^2 +
      ‖star (realBasis u) * realBasis v - star (realBasis v) * realBasis u‖^2 = 8 :=
  (h (Subsingleton.elim u v)).elim

private theorem complex_pair (u v : Fin 2) (h : u ≠ v) :
    ‖complexBasis u * star (complexBasis v) - complexBasis v * star (complexBasis u)‖^2 +
      ‖star (complexBasis u) * complexBasis v - star (complexBasis v) * complexBasis u‖^2 = 8 := by
  simp_rw [complexBasis_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  fin_cases u <;> fin_cases v <;> norm_num [Complex.mul_re, Complex.mul_im] at *

private theorem quaternion_pair (u v : Fin 4) (h : u ≠ v) :
    ‖quaternionBasis u * star (quaternionBasis v) - quaternionBasis v * star (quaternionBasis u)‖^2 +
      ‖star (quaternionBasis u) * quaternionBasis v - star (quaternionBasis v) * quaternionBasis u‖^2 = 8 := by
  have hn (x : ℍ[ℝ]) : ‖x‖^2 = Quaternion.normSq x := by
    rw [Quaternion.normSq_eq_norm_mul_self, pow_two]
  simp_rw [quaternionBasis_apply, hn, Quaternion.normSq_def']
  fin_cases u <;> fin_cases v <;>
    norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at *

/-- GOE, for every positive matrix order and sample count. -/
theorem goe_expectation (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (hσ : 0 < σ) :
    (∫ z : EuclideanSpace ℝ (Fin m × UnitIndex (Fin n) (Fin 1)),
        ddvv (sample realBasis (σ • z)) ∂gaussianCoordinates _) =
      let d : ℝ := n + n.choose 2
      (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2)) := by
  have h := expectation_general (A := ℝ) (κ := Fin 1) (α := Fin n) (ρ := Fin m) realBasis real_diagonal real_pair σ hσ
  dsimp only at h
  rw [card_unitIndex] at h
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one, mul_one, one_mul] using h

/-- GUE, for every positive matrix order and sample count. -/
theorem gue_expectation (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (hσ : 0 < σ) :
    (∫ z : EuclideanSpace ℝ (Fin m × UnitIndex (Fin n) (Fin 2)),
        ddvv (sample complexBasis (σ • z)) ∂gaussianCoordinates _) =
      let d : ℝ := n + 2 * n.choose 2
      2 * (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2)) := by
  have h := expectation_general (A := ℂ) (κ := Fin 2) (α := Fin n) (ρ := Fin m)
    complexBasis complex_diagonal complex_pair σ hσ
  dsimp only at h
  rw [card_unitIndex] at h
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h

/-- GSE with the paper's raw quaternionic Frobenius norm. -/
theorem gse_expectation (n m : ℕ) [NeZero n] [NeZero m] (σ : ℝ) (hσ : 0 < σ) :
    (∫ z : EuclideanSpace ℝ (Fin m × UnitIndex (Fin n) (Fin 4)),
        ddvv (sample quaternionBasis (σ • z)) ∂gaussianCoordinates _) =
      let d : ℝ := n + 4 * n.choose 2
      4 * (n : ℝ) * (m - 1) * (d - 1) / (d * (m * d + 2)) := by
  have h := expectation_general (A := ℍ[ℝ]) (κ := Fin 4) (α := Fin n) (ρ := Fin m) quaternionBasis
    quaternion_diagonal quaternion_pair σ hσ
  dsimp only at h
  rw [card_unitIndex] at h
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h

end

end D5.S3.LinearAlgebra.Matrix.GaussianDDVV
