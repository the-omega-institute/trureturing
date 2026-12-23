/- GID: D5/S3/Quantum/Decoherence/PechukasAssignment
   generality: I
   mirror-B: D5/B/S3/Quantum/Decoherence/PechukasAssignment
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Positive consistent assignments on the full state space append one fixed density matrix. -/

import D5.S3.Quantum.Information.PartialTraceMutualInformation
import D5.S3.Quantum.Reduction.PositiveRefinementRigidity

/-! # Finite-dimensional positive consistent assignments

Rodríguez-Rosario, Modi and Aspuru-Guzik, Phys. Rev. A 81, 012313,
Theorem 1 and its following remark (DOI 10.1103/PhysRevA.81.012313).
The two conditions are tested on normalized density operators. -/

namespace D5.S3.Quantum.Decoherence.PechukasAssignment
noncomputable section
open Matrix
open scoped Kronecker BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Reduction.PositiveRefinementRigidity (eq_of_projection_eq)
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

private theorem system_mul_entry (Q : Matrix S S ℂ) (A : Matrix (S × E) (S × E) ℂ)
    (i j : S) (a b : E) :
    ((Q ⊗ₖ (1 : Matrix E E ℂ)) * A) (i,a) (j,b) = ∑ k, Q i k * A (k,a) (j,b) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

private theorem mul_system_entry (Q : Matrix S S ℂ) (A : Matrix (S × E) (S × E) ℂ)
    (i j : S) (a b : E) :
    (A * (Q ⊗ₖ (1 : Matrix E E ℂ))) (i,a) (j,b) = ∑ k, A (i,a) (k,b) * Q k j := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

private theorem partialTrace_system_mul (Q : Matrix S S ℂ) (A : Matrix (S × E) (S × E) ℂ) :
    partialTraceRight ((Q ⊗ₖ (1 : Matrix E E ℂ)) * A) = Q * partialTraceRight A := by
  ext i j
  change (∑ a, ((Q ⊗ₖ (1 : Matrix E E ℂ)) * A) (i,a) (j,a)) = _
  simp only [system_mul_entry]
  simp only [Matrix.mul_apply, partialTraceRight, Finset.mul_sum]
  exact Finset.sum_comm

private theorem joint_support {P : Matrix S S ℂ} (hp : IsStarProjection P)
    {A : Matrix (S × E) (S × E) ℂ} (ha : A.PosSemidef) (hm : partialTraceRight A = P) :
    A * (P ⊗ₖ (1 : Matrix E E ℂ)) = A ∧ (P ⊗ₖ (1 : Matrix E E ℂ)) * A = A := by
  let C := (1 - P) ⊗ₖ (1 : Matrix E E ℂ)
  have hP : Pᴴ = P := hp.isSelfAdjoint
  have hC : Cᴴ = C := by
    simp [C, conjTranspose_kronecker, hP]
  have hCC : C * C = C := by
    simp [C, ← mul_kronecker_mul, hp.one_sub.isIdempotentElem.eq]
  have htr : (C * A).trace = 0 := by
    change (((1 - P) ⊗ₖ (1 : Matrix E E ℂ)) * A).trace = 0
    rw [← trace_partialTraceRight, partialTrace_system_mul, hm, sub_mul, one_mul,
      hp.isIdempotentElem.eq, sub_self, Matrix.trace_zero]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  change A = Bᴴ * B at hB
  have hbc : B * C = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    calc
      ((B * C)ᴴ * (B * C)).trace = (C * A * C).trace := by
        rw [hB, conjTranspose_mul, hC]; simp only [Matrix.mul_assoc]
      _ = (C * C * A).trace := trace_mul_cycle _ _ _
      _ = 0 := by rw [hCC, htr]
  have hr : A * C = 0 := by rw [hB, Matrix.mul_assoc, hbc, Matrix.mul_zero]
  have hl : C * A = 0 := by
    simpa only [conjTranspose_mul, ha.isHermitian.eq, hC, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hr
  have he : C = 1 - P ⊗ₖ (1 : Matrix E E ℂ) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [C, Matrix.one_apply, Prod.ext_iff, hij, hab, sub_mul]
  rw [he, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hr
  rw [he, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hl
  exact ⟨hr.symm, hl.symm⟩

private theorem extend_positive
    (F : Matrix S S ℂ →ₗ[ℂ] Matrix (S × E) (S × E) ℂ)
    (h : ∀ ρ, ρ.PosSemidef → ρ.trace = 1 →
      (F ρ).PosSemidef ∧ partialTraceRight (F ρ) = ρ)
    (A : Matrix S S ℂ) (hA : A.PosSemidef) :
    (F A).PosSemidef ∧ partialTraceRight (F A) = A := by
  by_cases hz : A.trace = 0
  · rw [hA.trace_eq_zero_iff.mp hz, map_zero]
    exact ⟨PosSemidef.zero, by ext; simp [partialTraceRight]⟩
  have hinv : 0 ≤ A.trace⁻¹ := inv_nonneg.mpr hA.trace_nonneg
  have hρ := h (A.trace⁻¹ • A) (hA.smul hinv) (by simp [Matrix.trace_smul, hz])
  constructor
  · simpa only [map_smul, smul_smul, mul_inv_cancel₀ hz, one_smul]
      using hρ.1.smul hA.trace_nonneg
  · have hm := congrArg (A.trace • ·) hρ.2
    rw [map_smul] at hm
    ext i j
    have he := congrArg (fun M : Matrix S S ℂ => M i j) hm
    simpa [partialTraceRight, Matrix.smul_apply, Finset.mul_sum, hz] using he

private def multiplyIdentityImage
    (A : Matrix (S × E) (S × E) ℂ) (left : Bool) :
    Matrix S S ℂ →ₗ[ℂ] Matrix (S × E) (S × E) ℂ where
  toFun X := if left then (X ⊗ₖ (1 : Matrix E E ℂ)) * A else A * (X ⊗ₖ (1 : Matrix E E ℂ))
  map_add' X Y := by cases left <;> simp [add_kronecker, add_mul, mul_add]
  map_smul' c X := by cases left <;> simp [smul_kronecker, smul_mul_assoc, mul_smul_comm]

private theorem assignment_intertwines
    (F : Matrix S S ℂ →ₗ[ℂ] Matrix (S × E) (S × E) ℂ)
    (h : ∀ A, A.PosSemidef → (F A).PosSemidef ∧ partialTraceRight (F A) = A)
    (left : Bool) : F = multiplyIdentityImage (F 1) left := by
  apply eq_of_projection_eq
  intro P hP hPP
  have hp : IsStarProjection P := ⟨hPP, hP⟩
  have hs := h P hp.nonneg.posSemidef
  have hq := h (1 - P) hp.one_sub.nonneg.posSemidef
  have hpA := joint_support hp hs.1 hs.2
  have hqA := joint_support hp.one_sub hq.1 hq.2
  have hcomp : (1 - P) ⊗ₖ (1 : Matrix E E ℂ) = 1 - P ⊗ₖ (1 : Matrix E E ℂ) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Matrix.one_apply, Prod.ext_iff, hij, hab, sub_mul]
  rw [hcomp, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_self, sub_eq_self] at hqA
  have hsum : F 1 = F P + F (1 - P) := by rw [← map_add]; congr 1; abel
  cases left
  · change F P = F 1 * (P ⊗ₖ (1 : Matrix E E ℂ))
    rw [hsum, add_mul, hpA.1, hqA.1, add_zero]
  · change F P = (P ⊗ₖ (1 : Matrix E E ℂ)) * F 1
    rw [hsum, mul_add, hpA.2, hqA.2, add_zero]

/-- A linear extension is positive and consistent on every density matrix exactly when it
appends a single density matrix to every system operator. -/
theorem positive_consistent_assignment_iff_product
    [Nonempty S] (F : Matrix S S ℂ →ₗ[ℂ] Matrix (S × E) (S × E) ℂ) :
    (∀ ρ, ρ.PosSemidef → ρ.trace = 1 →
      (F ρ).PosSemidef ∧ partialTraceRight (F ρ) = ρ) ↔
      ∃ τ : Matrix E E ℂ, τ.PosSemidef ∧ τ.trace = 1 ∧ ∀ X, F X = X ⊗ₖ τ := by
  constructor
  · intro hd
    have h := extend_positive F hd
    have hl := assignment_intertwines F h true
    have hr := assignment_intertwines F h false
    let s : S := Classical.choice ‹Nonempty S›
    let τ := (F 1).submatrix (Prod.mk s) (Prod.mk s)
    have h1 := h 1 PosSemidef.one
    refine ⟨τ, h1.1.submatrix _, ?_, ?_⟩
    · simpa [τ, partialTraceRight, Matrix.trace, Matrix.diag_apply]
        using congrArg (fun M : Matrix S S ℂ => M s s) h1.2
    · have hc (X : Matrix S S ℂ) :
          (X ⊗ₖ (1 : Matrix E E ℂ)) * F 1 = F 1 * (X ⊗ₖ (1 : Matrix E E ℂ)) :=
        (LinearMap.congr_fun hl X).symm.trans (LinearMap.congr_fun hr X)
      have hI : F 1 = (1 : Matrix S S ℂ) ⊗ₖ τ := by
        ext ⟨i,a⟩ ⟨j,b⟩
        have he := congrArg (fun M : Matrix (S × E) (S × E) ℂ => M (s,a) (j,b))
          (hc (Matrix.single s i 1))
        by_cases hij : i = j
        · subst j
          simpa [system_mul_entry, mul_system_entry, Matrix.single, τ] using he
        · simpa [system_mul_entry, mul_system_entry, Matrix.single, hij, Ne.symm hij] using he
      intro X
      calc
        F X = (X ⊗ₖ (1 : Matrix E E ℂ)) * F 1 := LinearMap.congr_fun hl X
        _ = X ⊗ₖ τ := by rw [hI, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  · rintro ⟨τ, hτ, htr, hf⟩ ρ hρ _
    rw [hf]
    refine ⟨hρ.kronecker hτ, ?_⟩
    ext i j
    change (∑ b, ρ i j * τ b b) = ρ i j
    rw [← Finset.mul_sum]
    change ρ i j * τ.trace = ρ i j
    rw [htr, mul_one]

#print axioms positive_consistent_assignment_iff_product
end
end D5.S3.Quantum.Decoherence.PechukasAssignment
