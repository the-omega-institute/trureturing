/- GID: D5/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/PellMixedMemoryGate/Stationary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify stationary binary rational memory and prove its exact Pell entropy bound. -/

import D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Diagonal

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary

open D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Diagonal (half_turn_norms)

def hadamard : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, -1]

def mixedState (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(1+t)/2, t/2; t/2, (1-t)/2]

private theorem stationary_coordinates (p q : ℚ) :
    hadamard * !![p, q; q, 1-p] * hadamard = (2 : ℚ) • !![p, q; q, 1-p] ↔
      2*p-1 = 2*q := by
  constructor
  · intro h
    have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 0) h
    simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two] at e
    linarith
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private theorem mixed_form_isHermitian (t : ℚ) : (mixedState t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mixedState, Matrix.conjTranspose_apply]

private theorem mixed_quadratic (t : ℚ) (x : Fin 2 → ℚ) :
    star x ⬝ᵥ (mixedState t *ᵥ x) =
      ((1+t)/2)*x 0 ^2 + 2*(t/2)*x 0*x 1 + ((1-t)/2)*x 1 ^2 := by
  simp [mixedState, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem mixed_state_positive_iff (t : ℚ) :
    (mixedState t).PosSemidef ↔ 2*t^2 ≤ 1 := by
  constructor
  · intro positive
    have h (x : Fin 2 → ℚ) := positive.dotProduct_mulVec_nonneg x
    have aa := h ![1,0]
    rw [mixed_quadratic] at aa
    norm_num at aa
    by_cases az : 1+t=0
    · have neg := h ![2,1]
      rw [mixed_quadratic] at neg
      norm_num at neg
      linarith
    have ap : 0 < (1+t)/2 := lt_of_le_of_ne aa (by intro h; apply az; linarith)
    have test := h ![-(t/2),(1+t)/2]
    rw [mixed_quadratic] at test
    norm_num at test
    have factor : 0 ≤ ((1+t)/2) * (((1+t)/2)*((1-t)/2)-(t/2)^2) := by
      linarith only [test, show
        ((1+t)/2) * (((1+t)/2)*((1-t)/2)-(t/2)^2) =
          ((1+t)/2)*(-(t/2))^2 +(t/2)*(-(t/2))*((1+t)/2)*2 +
            ((1-t)/2)*((1+t)/2)^2 by ring]
    have det := nonneg_of_mul_nonneg_right factor ap
    nlinarith
  · intro range
    have ap : 0 < (1+t)/2 := by nlinarith [sq_nonneg (t+1)]
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨mixed_form_isHermitian t, fun x => ?_⟩
    rw [mixed_quadratic]
    apply nonneg_of_mul_nonneg_right _ ap
    calc
      _ = (((1+t)/2)*x 0+(t/2)*x 1)^2 +
          ((((1+t)/2)*((1-t)/2)-(t/2)^2)*(x 1)^2) := by ring
      _ ≥ 0 := add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem stationary_mixed_state_iff (p q : ℚ) :
    (hadamard * !![p,q; q,1-p] * hadamard = (2 : ℚ) • !![p,q; q,1-p] ∧
      (!![p,q; q,1-p] : Matrix (Fin 2) (Fin 2) ℚ).PosSemidef) ↔
    ∃ t : ℚ, (!![p,q; q,1-p] : Matrix (Fin 2) (Fin 2) ℚ) = mixedState t ∧
      2*t^2 ≤ 1 := by
  constructor
  · rintro ⟨fix, positive⟩
    have coordinates := (stationary_coordinates p q).mp fix
    have h : (!![p,q; q,1-p] : Matrix (Fin 2) (Fin 2) ℚ) = mixedState (2*q) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mixedState] <;> linarith
    rw [h] at positive
    exact ⟨2*q, h, (mixed_state_positive_iff _).mp positive⟩
  · rintro ⟨t, h, positive⟩
    have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 0) h
    have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) h
    simp [mixedState] at h00 h01
    exact ⟨(stationary_coordinates p q).mpr (by linarith), h ▸ (mixed_state_positive_iff t).mpr positive⟩

theorem mixed_state_linear_entropy (t : ℚ) :
    1 - ((mixedState t)^2).trace = 1/2 - t^2 := by
  simp [mixedState, pow_two, Matrix.trace, Fin.sum_univ_two]
  ring

theorem mixed_state_pell_entropy (a b : ℤ) (pell : b^2-2*a^2=1) :
    (mixedState ((a : ℚ)/b)).PosSemidef ∧
      (mixedState ((a : ℚ)/b)).trace = 1 ∧
      1 - ((mixedState ((a : ℚ)/b))^2).trace = 1/(2*(b : ℚ)^2) := by
  have hb : b ≠ 0 := by
    intro zero
    subst b
    nlinarith [sq_nonneg a]
  have bNe : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hp : (b : ℚ)^2 - 2*(a : ℚ)^2 = 1 := by exact_mod_cast pell
  refine ⟨(mixed_state_positive_iff _).mpr ?_, ?_, ?_⟩
  · rw [div_pow, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_ne_zero bNe)]
    linarith
  · simp [mixedState, Matrix.trace, Fin.sum_univ_two]
    ring
  · rw [mixed_state_linear_entropy]
    field_simp
    linarith

theorem mixed_state_denominator_bound (a b : ℤ) (hb : b ≠ 0)
    (positive : (mixedState ((a : ℚ)/b)).PosSemidef) :
    1/(2*(b : ℚ)^2) ≤ 1 - ((mixedState ((a : ℚ)/b))^2).trace := by
  have bNe : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have range := (mixed_state_positive_iff _).mp positive
  have g : 2*(a : ℚ)^2 ≤ (b : ℚ)^2 := by
    have h := (div_le_iff₀ (sq_pos_of_ne_zero bNe)).mp
      (show 2*(a : ℚ)^2/(b : ℚ)^2 ≤ 1 by simpa [div_pow, mul_div_assoc] using range)
    simpa using h
  have gInt : 2*a^2 ≤ b^2 := by exact_mod_cast g
  have different : b^2 ≠ 2*a^2 := by
    intro eq
    have aNe : (a : ℚ) ≠ 0 := by
      intro z
      have : a = 0 := by exact_mod_cast z
      subst a
      simp at eq
      exact hb eq
    have castEq : (b : ℚ)^2 = 2*(a : ℚ)^2 := by exact_mod_cast eq
    have square : ((b : ℚ)/(a : ℚ))^2 = 2 := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ aNe)]
      exact castEq
    have det := congrArg (padicValRat 2) square
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from
      padicValRat.self (by decide : 1 < (2 : ℕ))] at det
    omega
  have integralGap : 1 ≤ b^2-2*a^2 := by omega
  rw [mixed_state_linear_entropy]
  have gapRat : (1 : ℚ) ≤ (b : ℚ)^2-2*(a : ℚ)^2 := by exact_mod_cast integralGap
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2*(b : ℚ)^2)]
  rw [div_pow]
  field_simp
  nlinarith

theorem mixed_joint_reuse_iff {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
    (D : Matrix (Fin 2) (Fin 2) ℚ) (J : Matrix K K ℚ) (skew : Jᵀ = -J)
    (square : J*J = -1) :
    let A : Matrix K K ℚ := 1 + J
    let U := (1/2 : ℚ) • (hadamard ⊗ₖ A)
    (∀ ρ : Matrix K K ℚ, ρ.PosSemidef → ρ.trace = 1 → U * (D ⊗ₖ ρ) * Uᵀ =
      D ⊗ₖ ((1/2 : ℚ) • (A * ρ * Aᵀ))) ↔
        hadamard * D * hadamard = (2 : ℚ) • D := by
  intro A U
  let W := hadamard
  have wtr : Wᵀ = W := by decide
  have utr : Uᵀ = (1/2 : ℚ) • (W ⊗ₖ Aᵀ) := by
    change ((1/2 : ℚ) • (W ⊗ₖ A))ᵀ = _
    rw [Matrix.transpose_smul, ← Matrix.kroneckerMap_transpose, wtr]
  have left (ρ : Matrix K K ℚ) :
      U * (D ⊗ₖ ρ) * Uᵀ =
        (1/4 : ℚ) • ((W*D*W) ⊗ₖ (A*ρ*Aᵀ)) := by
    rw [utr]
    change ((1/2 : ℚ) • (W ⊗ₖ A)) * (D ⊗ₖ ρ) * ((1/2 : ℚ) • (W ⊗ₖ Aᵀ)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, smul_smul]
    norm_num
  constructor
  · intro h
    obtain ⟨_, aat⟩ := half_turn_norms J skew square
    let s : ℚ := (Fintype.card K : ℚ)⁻¹
    have cardPos : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    have spos : 0 < s := inv_pos.mpr cardPos
    have scaled := h (s • (1 : Matrix K K ℚ)) (Matrix.PosSemidef.one.smul spos.le) (by
      rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      exact inv_mul_cancel₀ cardPos.ne')
    have atOne : U * (D ⊗ₖ (1 : Matrix K K ℚ)) * Uᵀ =
        D ⊗ₖ ((1/2 : ℚ) • (A * 1 * Aᵀ)) := by
      apply smul_right_injective (Matrix (Fin 2 × K) (Fin 2 × K) ℚ) spos.ne'
      simpa only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
        smul_comm (1/2 : ℚ) s] using scaled
    rw [left, Matrix.mul_one] at atOne
    change A * Aᵀ = _ at aat
    rw [aat, Matrix.kronecker_smul, smul_smul, smul_smul] at atOne
    norm_num at atOne
    let e : K := Classical.choice inferInstance
    ext i j
    have entry := congrArg (fun M : Matrix (Fin 2 × K) (Fin 2 × K) ℚ => M (i,e) (j,e)) atOne
    simp only [Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply, ite_true, mul_one,
      smul_eq_mul] at entry ⊢
    linarith
  · intro h ρ _ _
    have hh : W*D*W = (2 : ℚ) • D := h
    rw [left, hh, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    norm_num

end D5.S3.Quantum.Measurement.Dephasing.PellMixedMemoryGate.Stationary
