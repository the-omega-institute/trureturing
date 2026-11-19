import D5.S3.Quantum.Semigroups.WuRankOneEndpointFloor

noncomputable section

open Matrix Kronecker
open scoped Matrix MatrixOrder ComplexOrder

namespace WuRankOneEndpointFloor

/-- The output block in the lexicographic tensor formula. -/
def R (θ : ℝ) : Qubit :=
  !![↑((1 + 4 * θ) / 6), ↑(lambda * Real.sqrt (θ * (1 - θ)));
     ↑(lambda * Real.sqrt (θ * (1 - θ))), ↑((5 - 4 * θ) / 6)]

private def centered (θ : ℝ) : Qubit := R θ - (1 / 2 : ℝ) • 1

private theorem lambda_sq' : lambda ^ 2 = 2 / 3 :=
  Real.sq_sqrt (by norm_num)

private theorem lambda_pos' : 0 < lambda :=
  Real.sqrt_pos.2 (by norm_num)

private theorem centered_sq (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    centered θ * centered θ = ((1 + 2 * θ * (1 - θ)) / 9 : ℝ) • (1 : Qubit) := by
  have hs := Real.sq_sqrt (mul_nonneg hθ (sub_nonneg.mpr hθ'))
  have hd : ((1 + 4 * θ) / 6 - 1 / 2)^2 +
      (lambda * Real.sqrt (θ * (1 - θ)))^2 = (1 + 2 * θ * (1 - θ)) / 9 := by
    rw [mul_pow, lambda_sq', hs]
    ring
  have hd' : ((5 - 4 * θ) / 6 - 1 / 2)^2 +
      (lambda * Real.sqrt (θ * (1 - θ)))^2 = (1 + 2 * θ * (1 - θ)) / 9 := by
    rw [mul_pow, lambda_sq', hs]
    ring
  have hdC := congrArg Complex.ofReal hd
  have hdC' := congrArg Complex.ofReal hd'
  push_cast at hdC hdC'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centered, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul] <;>
    push_cast <;>
    first
    | (ring <;> done)
    | (linear_combination hdC <;> done)
    | (linear_combination hdC' <;> done)

private theorem R_hermitian (θ : ℝ) : (R θ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]

theorem R_floor (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    ((1 - lambda) / 2 : ℝ) • (1 : Qubit) ≤ R θ := by
  let k := lambda / 2
  let c := (1 + 2 * θ * (1 - θ)) / 9
  let S : Qubit := R θ - ((1 - lambda) / 2 : ℝ) • 1
  have hc : 0 ≤ 1 / 6 - c := by dsimp [c]; nlinarith [sq_nonneg (θ - 1/2)]
  have hk : k * k = 1 / 6 := by dsimp [k]; nlinarith [lambda_sq']
  have hS : S = centered θ + k • 1 := by
    dsimp [S, centered, k]
    module
  have hSH : Sᴴ = S := by
    have hR := (R_hermitian θ).eq
    simp [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hR]
  have hcert : Sᴴ * S + (1 / 6 - c) • (1 : Qubit) = lambda • S := by
    rw [hSH, hS, add_mul, mul_add, mul_add, centered_sq θ hθ hθ']
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_smul, hk]
    change c • (1 : Qubit) + k • centered θ + (k • centered θ + (1 / 6 : ℝ) • 1) +
      (1 / 6 - c) • 1 = lambda • (centered θ + k • 1)
    have hlk : lambda * k = 1 / 3 := by dsimp [k]; nlinarith [lambda_sq']
    rw [smul_add, smul_smul, hlk]
    dsimp only [k]
    module
  have hpsd := (Matrix.posSemidef_conjTranspose_mul_self S).add
    (Matrix.PosSemidef.one.smul hc)
  rw [hcert] at hpsd
  have hout := hpsd.smul (inv_nonneg.mpr lambda_pos'.le)
  rw [smul_smul, inv_mul_cancel₀ lambda_pos'.ne', one_smul] at hout
  exact Matrix.le_iff.mpr hout

def canonical (θ : ℝ) : Mode → ℂ := fun i =>
  if i.1 = 0 then
    if i.2 = 0 then (Real.sqrt θ : ℂ) else (Real.sqrt (1 - θ) : ℂ)
  else 0

def weights : Qubit := diagonal ![(5 / 6 : ℂ), 1 / 6]

theorem canonical_output (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    A₁ (vecMulVec (canonical θ) (star (canonical θ))) = weights ⊗ₖ R θ := by
  have ha := Real.sq_sqrt hθ
  have hb := Real.sq_sqrt (sub_nonneg.mpr hθ')
  have hc := Real.sqrt_mul hθ (1 - θ)
  have ha' : (↑(Real.sqrt θ) : ℂ) * ↑(Real.sqrt θ) = (θ : ℂ) := by
    exact_mod_cast (show Real.sqrt θ * Real.sqrt θ = θ by simpa [pow_two] using ha)
  have hb' : (↑(Real.sqrt (1 - θ)) : ℂ) * ↑(Real.sqrt (1 - θ)) = ↑(1 - θ : ℝ) := by
    exact_mod_cast (show Real.sqrt (1 - θ) * Real.sqrt (1 - θ) = 1 - θ by
      simpa [pow_two] using hb)
  push_cast at hb'
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [A₁_apply, canonical, R, weights, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
      Fin.rev, hc, ← mul_assoc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    push_cast <;>
    first
    | (ring <;> done)
    | (linear_combination (25 / 36 : ℂ) * ha' + (5 / 36 : ℂ) * hb' <;> done)
    | (linear_combination (5 / 36 : ℂ) * ha' + (25 / 36 : ℂ) * hb' <;> done)
    | (linear_combination (5 / 36 : ℂ) * ha' + (1 / 36 : ℂ) * hb' <;> done)
    | (linear_combination (1 / 36 : ℂ) * ha' + (5 / 36 : ℂ) * hb' <;> done)

theorem canonical_floor (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    floor₁ • (1 : TwoMode) ≤ A₁ (vecMulVec (canonical θ) (star (canonical θ))) := by
  rw [canonical_output θ hθ hθ', Matrix.le_iff]
  have hweights : weights.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  have hlarge : ((1 - lambda) / 2 : ℝ) • weights - floor₁ • (1 : Qubit) =
      (4 * floor₁) • diagonal ![(1 : ℂ),0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weights, floor₁, Matrix.one_apply, Complex.real_smul] <;> push_cast <;> ring
  have hdiag : (diagonal ![(1 : ℂ),0]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> simp
  have hsum := (hweights.kronecker (Matrix.le_iff.mp (R_floor θ hθ hθ'))).add
    ((hdiag.smul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) floor_nonneg)).kronecker
      (Matrix.PosSemidef.one : (1 : Qubit).PosSemidef))
  rw [← hlarge] at hsum
  convert hsum using 1
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul] <;> ring

def attainingVector : Mode → ℂ := fun i =>
  if i = (1,0) then 1 else if i = (1,1) then -1 else 0

theorem canonical_attains :
    A₁ (vecMulVec (canonical (1/2)) (star (canonical (1/2)))) *ᵥ attainingVector =
      floor₁ • attainingVector ∧ attainingVector ≠ 0 := by
  rw [canonical_output _ (by norm_num) (by norm_num)]
  have hs : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [R, hs, weights, attainingVector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, floor₁, Complex.real_smul] <;>
      push_cast <;> ring
  · intro h
    have hz := congrFun h (1,0)
    norm_num [attainingVector] at hz

theorem canonical_unit (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    star (canonical θ) ⬝ᵥ canonical θ = 1 := by
  have ha := congrArg Complex.ofReal (Real.sq_sqrt hθ)
  have hb := congrArg Complex.ofReal (Real.sq_sqrt (sub_nonneg.mpr hθ'))
  push_cast at ha hb
  simp [canonical, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  linear_combination ha + hb

#print axioms R_floor
#print axioms canonical_output
#print axioms canonical_floor
#print axioms canonical_attains

end WuRankOneEndpointFloor
