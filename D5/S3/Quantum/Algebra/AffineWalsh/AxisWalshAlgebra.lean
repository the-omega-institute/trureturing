/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisWalshAlgebra
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisWalshAlgebra
   mirror-E: none(waiver:exact-rational-matrix-algebra)
   anchors: []
   utility: none
   digest: The one-axis affine image is the full Walsh lower block algebra over every characteristic-zero field. -/

import D5.S3.Quantum.Algebra.AffineWalsh.RationalExtension

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix

private def axisWalshLowerBlock (K : Type*) [Field K] : Subalgebra K (Matrix (Fin 4) (Fin 4) K) where
  carrier := {M | ∀ t ≠ 0, M 0 t = 0}
  add_mem' hX hY t ht := by simp [hX t ht, hY t ht]
  mul_mem' hX hY t ht := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = 0
    · simp [hj, hY t ht]
    · simp [hX j hj]
  algebraMap_mem' r t ht := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [Ne.symm ht]

/-- The one-axis affine operator algebra in Walsh coordinates is the full lower block algebra. -/
private theorem mem_axisWalshAdjoin_iff_lowerBlock (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 4) (Fin 4) K) :
    M ∈ Algebra.adjoin K ((Algebra.ofId ℚ K).mapMatrix '' axisGenerators) ↔
      ∀ j ≠ 0, M 0 j = 0 := by
  let mcast : Matrix (Fin 4) (Fin 4) ℚ →ₐ[ℚ] Matrix (Fin 4) (Fin 4) K := (Algebra.ofId ℚ K).mapMatrix
  let B := Algebra.adjoin K (mcast '' axisGenerators)
  change M ∈ B ↔ M ∈ axisWalshLowerBlock K
  have heq : B = axisWalshLowerBlock K := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩ t ht
      change (algebraMap ℚ K) (axisInWalsh a b 0 t) = 0
      rw [axis_excludes_constant a b t ht, map_zero]
    · intro N hN
      have hc : ∀ t ≠ 0, N 0 t = 0 := hN
      have hmap : (Algebra.adjoin ℚ axisGenerators).map mcast ≤ B.restrictScalars ℚ := by
        apply Subalgebra.map_le.mpr
        apply Algebra.adjoin_le
        intro Q hQ
        exact Algebra.subset_adjoin ⟨Q, hQ, rfl⟩
      have hunit (s t : Fin 4) (h : s = 0 → t = 0) : Matrix.single s t 1 ∈ B := by
        have hm := hmap (Subalgebra.mem_map.mpr
          ⟨Matrix.single s t (1 : ℚ), axis_single_mem s t h, rfl⟩)
        change mcast (Matrix.single s t (1 : ℚ)) ∈ B at hm
        have he : mcast (Matrix.single s t (1 : ℚ)) = Matrix.single s t 1 := by
          ext i j
          by_cases hi : i = s <;> by_cases hj : j = t <;>
            simp [mcast, Matrix.single_apply, hi, hj]
        rwa [he] at hm
      rw [Matrix.matrix_eq_sum_single N]
      apply B.sum_mem
      intro i _
      apply B.sum_mem
      intro j _
      by_cases hi : i = 0
      · subst i
        by_cases hj : j = 0
        · subst j
          simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using B.smul_mem (hunit 0 0 id) (N 0 0)
        · simp [hc j hj]
      · exact (by
          simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
            B.smul_mem (hunit i j (fun h => (hi h).elim)) (N i j))
  rw [heq]



/-- The image of the actual forward affine operators under the existing one-axis Walsh
change of basis consists of exactly the matrices with zero constant-output nonconstant-input block. -/
theorem axisForwardWalshImage_iff_lowerBlock (K : Type*) [Field K] [CharZero K]
    (M : Matrix (Fin 4) (Fin 4) K) :
    (∃ N ∈ Algebra.adjoin K
        (Set.range fun ab : Fin 4 × Fin 4 => (Algebra.ofId ℚ K).mapMatrix (affineAxis ab.1 ab.2)),
      let W := (Algebra.ofId ℚ K).mapMatrix axisWalsh
      W * N * W = M) ↔ ∀ j ≠ 0, M 0 j = 0 := by
  let W : Matrix (Fin 4) (Fin 4) K := (Algebra.ofId ℚ K).mapMatrix axisWalsh
  have hAxisSq : axisWalsh * axisWalsh = 1 := by
    simpa only [axisWalsh_symmetric] using axisWalsh_orthogonal
  have hw : W * W = 1 := by
    change (Algebra.ofId ℚ K).mapMatrix axisWalsh * (Algebra.ofId ℚ K).mapMatrix axisWalsh = 1
    rw [← map_mul, hAxisSq, map_one]
  let e : Matrix (Fin 4) (Fin 4) K →ₐ[K] Matrix (Fin 4) (Fin 4) K :=
    { toFun := fun X => W * X * W
      map_one' := by simp [hw]
      map_mul' X Y := by
        change W * (X * Y) * W = (W * X * W) * (W * Y * W)
        calc
          W * (X * Y) * W = W * (X * (W * W) * Y) * W := by rw [hw, mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' r := by simp [Algebra.algebraMap_eq_smul_one, hw] }
  let S : Set (Matrix (Fin 4) (Fin 4) K) :=
    Set.range fun ab : Fin 4 × Fin 4 => (Algebra.ofId ℚ K).mapMatrix (affineAxis ab.1 ab.2)
  have h : e '' S = (Algebra.ofId ℚ K).mapMatrix '' axisGenerators := by
    have pair (a b : Fin 4) : e ((Algebra.ofId ℚ K).mapMatrix (affineAxis a b)) =
        (Algebra.ofId ℚ K).mapMatrix (axisInWalsh a b) := by
      change W * (Algebra.ofId ℚ K).mapMatrix (affineAxis a b) * W = _
      simp only [W, axisInWalsh, axisWalsh_symmetric, map_mul]
    ext X
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact ⟨axisInWalsh a b, ⟨(a, b), rfl⟩, (pair a b).symm⟩
    · rintro ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      exact ⟨(Algebra.ofId ℚ K).mapMatrix (affineAxis a b), ⟨(a,b), rfl⟩, pair a b⟩
  change M ∈ (Algebra.adjoin K S).map e ↔ _
  rw [AlgHom.map_adjoin, h, mem_axisWalshAdjoin_iff_lowerBlock]


end D5.S3.Quantum.Algebra.AffineWalsh
