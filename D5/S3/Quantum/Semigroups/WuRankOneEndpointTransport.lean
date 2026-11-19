import D5.S3.Quantum.Semigroups.WuRankOneEndpointFloor

noncomputable section

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

namespace WuRankOneEndpointFloor

abbrev ParityIndex := Bit ⊕ Bit
abbrev ParityMatrix := Matrix ParityIndex ParityIndex ℂ

/-- The standard two-complex-coordinate representation of SU(2). -/
def spin (a b : ℂ) : Qubit := !![a, -star b; b, star a]

theorem spin_unitary (a b : ℂ) (h : a * star a + b * star b = 1) :
    spin a b * (spin a b)ᴴ = 1 ∧ (spin a b)ᴴ * spin a b = 1 := by
  simp only [← starRingEnd_apply] at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [spin, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply] <;>
    first | (ring <;> done) | linear_combination h

private theorem mate_spin (a b c d : ℂ) (C : Qubit) :
    mate (spin a b * C * (spin c d)ᴴ) = spin a b * mate C * (spin c d)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mate_entries, spin, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, map_mul, map_add] <;> ring

private theorem parityCross_spin (a b c d : ℂ) (C : Qubit) :
    parityCross (spin a b * C * (spin c d)ᴴ) =
      spin a b * parityCross C * (spin c d)ᴴ := by
  simp only [parityCross, mate_spin, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul]

private theorem trace_spin (U X : Qubit) (hU : Uᴴ * U = 1) :
    (U * X * Uᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hU, one_mul]

private theorem spin_diagonal (U D : Qubit) (s t : ℂ) (hU : U * Uᴴ = 1) :
    s • (U * D * Uᴴ) + t • (1 : Qubit) = U * (s • D + t • (1 : Qubit)) * Uᴴ := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]

def parityA (X : ParityMatrix) : ParityMatrix :=
  (A₁ (X.submatrix parity.symm parity.symm)).submatrix parity parity

private theorem parityA_apply (D C B : Qubit) :
    parityA (fromBlocks D C Cᴴ B) =
      fromBlocks (parityEven D B) (parityCross C) (parityCross C)ᴴ (parityOdd D B) := by
  apply parity_formula
  ext i j
  simp [Matrix.submatrix_apply]

def paritySpin (U V : Qubit) : ParityMatrix := fromBlocks U 0 0 V

private theorem paritySpin_blocks (U V D C B : Qubit) :
    paritySpin U V * fromBlocks D C Cᴴ B * (paritySpin U V)ᴴ =
      fromBlocks (U * D * Uᴴ) (U * C * Vᴴ) (U * C * Vᴴ)ᴴ (V * B * Vᴴ) := by
  simp [paritySpin, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem parity_covariance (a b c d : ℂ)
    (hab : a * star a + b * star b = 1) (hcd : c * star c + d * star d = 1)
    (D C B : Qubit) :
    let P := paritySpin (spin a b) (spin c d)
    parityA (P * fromBlocks D C Cᴴ B * Pᴴ) = P * parityA (fromBlocks D C Cᴴ B) * Pᴴ := by
  dsimp only
  rw [paritySpin_blocks, parityA_apply, parityA_apply, paritySpin_blocks]
  have hu := spin_unitary a b hab
  have hv := spin_unitary c d hcd
  rw [parityCross_spin]
  unfold parityEven parityOdd
  rw [trace_spin _ D hu.2, trace_spin _ B hv.2, spin_diagonal _ D _ _ hu.1,
    spin_diagonal _ B _ _ hv.1]

#print axioms mate_spin
#print axioms parity_covariance

end WuRankOneEndpointFloor
