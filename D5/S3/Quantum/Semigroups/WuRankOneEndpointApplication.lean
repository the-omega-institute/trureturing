import D5.S3.Quantum.Semigroups.WuRankOneEndpointCertificate
import D5.S3.Quantum.Semigroups.WuRankOneEndpointTransport

noncomputable section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

namespace WuRankOneEndpointFloor

private def mass (v : Bit → ℂ) : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)

private theorem mass_nonneg (v : Bit → ℂ) : 0 ≤ mass v :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private theorem spin_lift (v : Bit → ℂ) :
    ∃ a b : ℂ, a * star a + b * star b = 1 ∧
      spin a b *ᵥ ![(Real.sqrt (mass v) : ℂ), 0] = v := by
  by_cases hm : mass v = 0
  · have ha : v 0 = 0 := Complex.normSq_eq_zero.mp <| by
      have := Complex.normSq_nonneg (v 1)
      have := Complex.normSq_nonneg (v 0)
      unfold mass at hm
      linarith
    have hb : v 1 = 0 := Complex.normSq_eq_zero.mp <| by
      have := Complex.normSq_nonneg (v 0)
      have := Complex.normSq_nonneg (v 1)
      unfold mass at hm
      linarith
    refine ⟨1, 0, by simp, ?_⟩
    funext i
    fin_cases i <;> simp [spin, hm, ha, hb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · let r := Real.sqrt (mass v)
    have hr : r ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (mass_nonneg v) (Ne.symm hm))).ne'
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    refine ⟨v 0 / r, v 1 / r, ?_, ?_⟩
    · have hnorm : Complex.normSq (v 0 / (r : ℂ)) +
          Complex.normSq (v 1 / (r : ℂ)) = 1 := by
        rw [Complex.normSq_div, Complex.normSq_div, ← add_div, Complex.normSq_ofReal,
          ← pow_two, Real.sq_sqrt (mass_nonneg v)]
        exact div_self hm
      have hc := congrArg Complex.ofReal hnorm
      simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
        Complex.ofReal_one] at hc
      simpa [mul_comm, Complex.star_def] using hc
    · funext i
      fin_cases i <;> simp [spin, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrC] <;> exact div_mul_cancel₀ _ hrC

private theorem proj_blocks (v : ParityIndex → ℂ) :
    vecMulVec v (star v) =
      fromBlocks (vecMulVec (v ∘ Sum.inl) (star (v ∘ Sum.inl)))
        (vecMulVec (v ∘ Sum.inl) (star (v ∘ Sum.inr)))
        (vecMulVec (v ∘ Sum.inl) (star (v ∘ Sum.inr)))ᴴ
        (vecMulVec (v ∘ Sum.inr) (star (v ∘ Sum.inr))) := by
  ext (i | i) (j | j) <;> simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

private theorem proj_congr {n : Type*} [Fintype n]
    (U : Matrix n n ℂ) (v : n → ℂ) :
    U * vecMulVec v (star v) * Uᴴ = vecMulVec (U *ᵥ v) (star (U *ᵥ v)) := by
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem parityA_restrict (X : TwoMode) :
    parityA (X.submatrix parity parity) = (A₁ X).submatrix parity parity := by
  unfold parityA
  congr 2
  ext i j
  simp [Matrix.submatrix_apply]

private theorem parity_proj (v : Mode → ℂ) :
    (vecMulVec v (star v)).submatrix parity parity =
      vecMulVec (v ∘ parity) (star (v ∘ parity)) := rfl

private theorem mass_sum (v : Mode → ℂ) (hv : star v ⬝ᵥ v = 1) :
    mass (v ∘ parity ∘ Sum.inl) + mass (v ∘ parity ∘ Sum.inr) = 1 := by
  have h := congrArg Complex.re hv
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, ← Complex.normSq_eq_conj_mul_self,
    Complex.star_def] at h
  change Complex.normSq (v (0,0)) + Complex.normSq (v (1,1)) +
    (Complex.normSq (v (0,1)) + Complex.normSq (v (1,0))) = 1
  linarith

/-- The canonical rank-one output transports to every complex unit input. -/
theorem rank_one_floor (v : Mode → ℂ) (hv : star v ⬝ᵥ v = 1) :
    floor₁ • (1 : TwoMode) ≤ A₁ (vecMulVec v (star v)) := by
  let e := v ∘ parity ∘ Sum.inl
  let o := v ∘ parity ∘ Sum.inr
  let θ := mass e
  have hθ : 0 ≤ θ := mass_nonneg e
  have hm : mass o = 1 - θ := by
    have h := mass_sum v hv
    change θ + mass o = 1 at h
    linarith
  have hθ' : θ ≤ 1 := by have := mass_nonneg o; linarith
  obtain ⟨a,b,hab,he⟩ := spin_lift e
  obtain ⟨c,d,hcd,ho⟩ := spin_lift o
  let P := paritySpin (spin a b) (spin c d)
  have hP : P * Pᴴ = 1 := by
    simp [P, paritySpin, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_one, (spin_unitary a b hab).1, (spin_unitary c d hcd).1]
  let w := canonical θ ∘ parity
  have hwE : w ∘ Sum.inl = ![(Real.sqrt θ : ℂ), 0] := by
    funext i
    fin_cases i <;> rfl
  have hwO : w ∘ Sum.inr = ![(Real.sqrt (1 - θ) : ℂ), 0] := by
    funext i
    fin_cases i <;> rfl
  change spin a b *ᵥ ![(Real.sqrt θ : ℂ), 0] = e at he
  have hvw : P *ᵥ w = v ∘ parity := by
    simp only [P, paritySpin, Matrix.fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
      hwE, hwO, ← hm, he, ho]
    funext i
    cases i <;> rfl
  have hc :
      parityA (vecMulVec (v ∘ parity) (star (v ∘ parity))) =
        P * parityA (vecMulVec w (star w)) * Pᴴ := by
    have ht := parity_covariance a b c d hab hcd
      (vecMulVec (w ∘ Sum.inl) (star (w ∘ Sum.inl)))
      (vecMulVec (w ∘ Sum.inl) (star (w ∘ Sum.inr)))
      (vecMulVec (w ∘ Sum.inr) (star (w ∘ Sum.inr)))
    rw [← proj_blocks w] at ht
    change parityA (P * vecMulVec w (star w) * Pᴴ) =
      P * parityA (vecMulVec w (star w)) * Pᴴ at ht
    rwa [proj_congr, hvw] at ht
  have hOne : (1 : TwoMode).submatrix parity parity = (1 : ParityMatrix) :=
    Matrix.submatrix_one_equiv parity
  have hp := (Matrix.le_iff.mp (canonical_floor θ hθ hθ')).submatrix parity
  change ((A₁ (vecMulVec (canonical θ) (star (canonical θ)))).submatrix parity parity -
    floor₁ • (1 : TwoMode).submatrix parity parity).PosSemidef at hp
  rw [hOne, ← parityA_restrict, parity_proj] at hp
  change (parityA (vecMulVec w (star w)) - floor₁ • 1).PosSemidef at hp
  have hcong := hp.mul_mul_conjTranspose_same P
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hP, ← hc, ← parity_proj, parityA_restrict] at hcong
  apply Matrix.le_iff.mpr
  apply (Matrix.posSemidef_submatrix_equiv parity).mp
  change ((A₁ (vecMulVec v (star v))).submatrix parity parity -
    floor₁ • (1 : TwoMode).submatrix parity parity).PosSemidef
  rwa [hOne]

#print axioms rank_one_floor

end WuRankOneEndpointFloor
