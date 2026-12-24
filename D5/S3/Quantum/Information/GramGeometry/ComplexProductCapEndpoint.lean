/- GID: D5/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/ComplexProductCapEndpoint
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: The reciprocal product cap determines the maximally mixed finite complex state. -/

import D5.S3.Quantum.Matrix.CommutatorGap
import D5.S3.Quantum.Foundation.ComplexLocalTomography
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

/-! At the reciprocal cap, product orthonormal bases force every unit product
expectation to attain the cap. The spectral theorem extends their trace pairings
to arbitrary local Hermitian factors, so complex local tomography applies. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators Kronecker InnerProductSpace

namespace D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint

noncomputable section

/-- Coordinates of a pure product vector in the standard product basis. -/
private def productVector {m n : ℕ} (x : EuclideanSpace ℂ (Fin m))
    (y : EuclideanSpace ℂ (Fin n)) : Fin m × Fin n → ℂ :=
  fun i => x i.1 * y i.2

/-- The real part of the quadratic expectation in a pure product vector. -/
def productExpectation {m n : ℕ} (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  let z := productVector x y
  (star z ⬝ᵥ (A *ᵥ z)).re

private theorem conjTranspose_mul_self_of_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hU

private theorem mul_conjTranspose_self_of_mem_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hU

private theorem norm_unitaryColumn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (j : ι) :
    ‖(WithLp.toLp 2 (fun i => (U : Matrix ι ι ℂ) i j) : EuclideanSpace ℂ ι)‖ = 1 := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => (U : Matrix ι ι ℂ) i j)
  have hinner : ⟪v, v⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change (((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) j j) = 1
    rw [conjTranspose_mul_self_of_mem_unitary U.property, Matrix.one_apply_eq]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  change ((‖v‖ : ℝ) : ℂ) ^ 2 = 1 at hinner
  rw [← Complex.ofReal_pow] at hinner
  have hs := congrArg Complex.re hinner
  simp only [Complex.ofReal_re, Complex.one_re] at hs
  exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (hs.trans (one_pow 2).symm)

private theorem productExpectation_eq_diagonal {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin m × Fin n) :
    productExpectation A (WithLp.toLp 2 (fun i => U i j.1))
      (WithLp.toLp 2 (fun i => V i j.2)) =
      (((U ⊗ₖ V)ᴴ * (A * (U ⊗ₖ V))) j j).re := by
  rfl

/-- A trace-one matrix whose real product expectations are capped by the reciprocal
dimension attains that cap at every unit product vector. -/
private theorem productExpectation_eq_cap {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (htrace : A.trace = 1)
    (hcap : ∀ (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)),
      ‖x‖ = 1 → ‖y‖ = 1 → productExpectation A x y ≤ 1 / ((m : ℝ) * (n : ℝ)))
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    productExpectation A x y = 1 / ((m : ℝ) * (n : ℝ)) := by
  cases m with
  | zero => simp [Matrix.trace] at htrace
  | succ m =>
    cases n with
    | zero => simp [Matrix.trace] at htrace
    | succ n =>
      obtain ⟨U, hU⟩ :=
        D5.S3.Quantum.Matrix.CommutatorGap.exists_unitary_first_column x hx
      obtain ⟨V, hV⟩ :=
        D5.S3.Quantum.Matrix.CommutatorGap.exists_unitary_first_column y hy
      let Q := (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ
        (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      have hQ : Q * Qᴴ = 1 :=
        mul_conjTranspose_self_of_mem_unitary (Matrix.kronecker_mem_unitary U.property V.property)
      let B := Qᴴ * (A * Q)
      have hBtrace : B.trace = 1 := by
        change (Qᴴ * (A * Q)).trace = 1
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, one_mul, htrace]
      let cap : ℝ := 1 / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))
      have hdiagonal : ∀ j, (B j j).re ≤ cap := by
        intro j
        rw [← productExpectation_eq_diagonal A U V j]
        exact hcap _ _ (norm_unitaryColumn U j.1) (norm_unitaryColumn V j.2)
      have hsum : ∑ j, (B j j).re = 1 := by
        simpa only [Matrix.trace, Matrix.diag_apply, map_sum, Complex.reCLM_apply, Complex.one_re]
          using congrArg Complex.reCLM hBtrace
      have hsumCap : ∑ _j : Fin (m + 1) × Fin (n + 1), cap = 1 := by
        have hdim : (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        exact mul_div_cancel₀ 1 hdim
      have hsaturates : ∀ j, (B j j).re = cap := by
        intro j
        apply le_antisymm (hdiagonal j)
        by_contra! hj
        have hlt : ∑ i, (B i i).re < ∑ _i : Fin (m + 1) × Fin (n + 1), cap :=
          Finset.sum_lt_sum (fun i _ => hdiagonal i) ⟨j, Finset.mem_univ j, hj⟩
        rw [hsum, hsumCap] at hlt
        exact (lt_irrefl _ hlt)
      have hcolU : (WithLp.toLp 2 (fun i => (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i 0) :
          EuclideanSpace ℂ (Fin (m + 1))) = x := by
        ext i
        exact hU i
      have hcolV : (WithLp.toLp 2 (fun i => (V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i 0) :
          EuclideanSpace ℂ (Fin (n + 1))) = y := by
        ext i
        exact hV i
      have hfirst := hsaturates (0, 0)
      rw [← productExpectation_eq_diagonal A U V (0, 0), hcolU, hcolV] at hfirst
      exact hfirst

/-- For a unit vector, its outer product is the orthogonal projector onto its line. -/
private def projectorOfUnitVector {ι : Type*} [Fintype ι] (u : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp u))

private theorem hermitian_eq_sum_eigenprojectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = ∑ i, hA.eigenvalues i • projectorOfUnitVector (hA.eigenvectorBasis i) := by
  ext j k
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, projectorOfUnitVector, Matrix.vecMulVec,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply]
  ring

/-- Agreement on all products of normalized rank-one projectors extends to all
products of Hermitian matrices. -/
private theorem hermitian_product_tests_eq_of_rank_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M₁ M₂ : Matrix (ι × κ) (ι × κ) ℂ)
    (h : ∀ (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ), ‖u‖ = 1 → ‖v‖ = 1 →
      (M₁ * (projectorOfUnitVector u ⊗ₖ projectorOfUnitVector v)).trace =
        (M₂ * (projectorOfUnitVector u ⊗ₖ projectorOfUnitVector v)).trace) :
    ∀ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), Aᴴ = A → Bᴴ = B →
      (M₁ * (A ⊗ₖ B)).trace = (M₂ * (A ⊗ₖ B)).trace := by
  classical
  let kron : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
    Matrix.kroneckerBilinear
  have sumLeft (a : ι → Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
      (∑ i, a i) ⊗ₖ B = ∑ i, a i ⊗ₖ B :=
    map_sum (kron.flip B) a Finset.univ
  have sumRight (A : Matrix ι ι ℂ) (b : κ → Matrix κ κ ℂ) :
      A ⊗ₖ (∑ j, b j) = ∑ j, A ⊗ₖ b j :=
    map_sum (kron A) b Finset.univ
  have left (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
      (v : EuclideanSpace ℂ κ) (hv : ‖v‖ = 1) :
      (M₁ * (A ⊗ₖ projectorOfUnitVector v)).trace =
        (M₂ * (A ⊗ₖ projectorOfUnitVector v)).trace := by
    rw [hermitian_eq_sum_eigenprojectors A hA]
    simp only [sumLeft, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (hA.eigenvalues i • ·) (h _ v (hA.eigenvectorBasis.orthonormal.norm_eq_one i) hv)
  intro A B hA hB
  have hB' : B.IsHermitian := hB
  rw [hermitian_eq_sum_eigenprojectors B hB']
  simp only [sumRight, Matrix.kronecker_smul, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (hB'.eigenvalues j • ·)
      (left A hA _ (hB'.eigenvectorBasis.orthonormal.norm_eq_one j))

/-- Normalized local rank-one projectors separate arbitrary finite complex bipartite
matrices under the trace pairing. -/
private theorem complex_rank_one_product_tomography_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M₁ M₂ : Matrix (ι × κ) (ι × κ) ℂ) :
    (∀ (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ), ‖u‖ = 1 → ‖v‖ = 1 →
      (M₁ * (projectorOfUnitVector u ⊗ₖ projectorOfUnitVector v)).trace =
        (M₂ * (projectorOfUnitVector u ⊗ₖ projectorOfUnitVector v)).trace) ↔ M₁ = M₂ := by
  constructor
  · intro h
    exact (Foundation.ComplexLocalTomography.complex_local_tomography_iff M₁ M₂).mp
      (hermitian_product_tests_eq_of_rank_one M₁ M₂ h)
  · rintro rfl u v _ _
    rfl

/-- The maximally mixed matrix in the standard product basis. -/
def maximallyMixed (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
  ((1 / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) • 1

private theorem productProjectors_eq_outer {m n : ℕ}
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) :
    projectorOfUnitVector x ⊗ₖ projectorOfUnitVector y =
      Matrix.vecMulVec (productVector x y) (star (productVector x y)) := by
  ext i j
  change (x i.1 * star (x j.1)) * (y i.2 * star (y j.2)) =
    (x i.1 * y i.2) * star (x j.1 * y j.2)
  rw [star_mul]
  ring

private theorem trace_mul_outer {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    (A * Matrix.vecMulVec z (star z)).trace = star z ⬝ᵥ (A *ᵥ z) := by
  have hmul : A * Matrix.vecMulVec z (star z) =
      Matrix.vecMulVec (A *ᵥ z) (star z) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  rw [hmul, Matrix.trace_vecMulVec, dotProduct_comm]

private theorem trace_unitProjector {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) :
    (projectorOfUnitVector u).trace = 1 := by
  rw [projectorOfUnitVector, Matrix.trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hu]
  simp

private theorem trace_mul_productProjectors_im_eq_zero {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)) :
    (A * (projectorOfUnitVector x ⊗ₖ projectorOfUnitVector y)).trace.im = 0 := by
  let P := projectorOfUnitVector x ⊗ₖ projectorOfUnitVector y
  have hP : Pᴴ = P := by
    change (projectorOfUnitVector x ⊗ₖ projectorOfUnitVector y)ᴴ =
      projectorOfUnitVector x ⊗ₖ projectorOfUnitVector y
    rw [productProjectors_eq_outer]
    ext i j
    simp [Matrix.vecMulVec, mul_comm]
  have hstar : star (A * P).trace = (A * P).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hP,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  change (star (A * P).trace).im = (A * P).trace.im at him
  simp only [Complex.star_def, Complex.conj_im] at him
  change (A * P).trace.im = 0
  linarith

private theorem trace_mixed_mul_productProjectors {m n : ℕ}
    (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (maximallyMixed m n * (projectorOfUnitVector x ⊗ₖ projectorOfUnitVector y)).trace =
      ((1 / ((m : ℝ) * (n : ℝ)) : ℝ) : ℂ) := by
  rw [maximallyMixed, Matrix.smul_mul, one_mul, Matrix.trace_smul, Matrix.trace_kronecker,
    trace_unitProjector x hx, trace_unitProjector y hy, mul_one, smul_eq_mul, mul_one]

/-- A trace-one Hermitian matrix bounded by the reciprocal dimension on all unit
product vectors is maximally mixed. -/
theorem eq_maximallyMixed_of_product_cap {m n : ℕ}
    (A : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hA : A.IsHermitian) (htrace : A.trace = 1)
    (hcap : ∀ (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)),
      ‖x‖ = 1 → ‖y‖ = 1 → productExpectation A x y ≤ 1 / ((m : ℝ) * (n : ℝ))) :
    A = maximallyMixed m n := by
  apply (complex_rank_one_product_tomography_iff A (maximallyMixed m n)).mp
  intro x y hx hy
  rw [trace_mixed_mul_productProjectors x y hx hy]
  apply Complex.ext
  · rw [Complex.ofReal_re, productProjectors_eq_outer, trace_mul_outer]
    exact productExpectation_eq_cap A htrace hcap x y hx hy
  · rw [Complex.ofReal_im]
    exact trace_mul_productProjectors_im_eq_zero A hA x y

/-- In nonempty local dimensions, the maximally mixed matrix satisfies all the
hypotheses of the uniqueness theorem. -/
theorem maximallyMixed_feasible {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (maximallyMixed m n).IsHermitian ∧ (maximallyMixed m n).trace = 1 ∧
    ∀ (x : EuclideanSpace ℂ (Fin m)) (y : EuclideanSpace ℂ (Fin n)),
      ‖x‖ = 1 → ‖y‖ = 1 →
        productExpectation (maximallyMixed m n) x y ≤ 1 / ((m : ℝ) * (n : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · change (maximallyMixed m n)ᴴ = _
    simp [maximallyMixed, Matrix.conjTranspose_smul]
  · have hdim : (m : ℝ) * (n : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)
    simp only [maximallyMixed, Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, div_mul_cancel₀ 1 hdim, Complex.ofReal_one]
  · intro x y hx hy
    apply le_of_eq
    have h := congrArg Complex.re (trace_mixed_mul_productProjectors x y hx hy)
    rw [productProjectors_eq_outer, trace_mul_outer, Complex.ofReal_re] at h
    exact h

/-- On the five-by-five product space, the reciprocal product cap is exactly
1/25 and every rank-five orthogonal projector reads 1/5. Idempotence suffices
for the trace computation. -/
theorem rank_five_readout_of_product_cap
    (A P : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ)
    (hA : A.IsHermitian) (htrace : A.trace = 1)
    (hcap : ∀ (x y : EuclideanSpace ℂ (Fin 5)),
      ‖x‖ = 1 → ‖y‖ = 1 → productExpectation A x y ≤ 1 / 25)
    (hP : P * P = P) (hRank : P.rank = 5) :
    (A * P).trace = (1 : ℂ) / 5 := by
  have hcap' : ∀ (x y : EuclideanSpace ℂ (Fin 5)),
      ‖x‖ = 1 → ‖y‖ = 1 → productExpectation A x y ≤ 1 / ((5 : ℝ) * 5) := by
    norm_num at hcap ⊢
    exact hcap
  have hMap : IsIdempotentElem P.toLin' :=
    (show IsIdempotentElem P from hP).map
      (Matrix.toLinAlgEquiv' : Matrix (Fin 5 × Fin 5) (Fin 5 × Fin 5) ℂ ≃ₐ[ℂ]
        Module.End ℂ ((Fin 5 × Fin 5) → ℂ))
  have hTrace := (LinearMap.IsIdempotentElem.isProj_range P.toLin' hMap).trace
  rw [Matrix.trace_toLin'_eq] at hTrace
  change P.trace = (P.rank : ℂ) at hTrace
  rw [eq_maximallyMixed_of_product_cap A hA htrace hcap', maximallyMixed,
    Matrix.smul_mul, one_mul, Matrix.trace_smul, hTrace, hRank, smul_eq_mul]
  norm_num

end
end D5.S3.Quantum.Information.GramGeometry.ComplexProductCapEndpoint
