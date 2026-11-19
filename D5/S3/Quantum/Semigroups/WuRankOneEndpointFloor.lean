import D5.S3.Quantum.Foundation.FiniteKrausChannel
import D5.S3.Quantum.Information.Pauli.PauliMatrix
import Mathlib.Analysis.Matrix.Order

noncomputable section

open Matrix Kronecker
open scoped Matrix MatrixOrder ComplexOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf

namespace WuRankOneEndpointFloor

abbrev Bit := Fin 2
abbrev Mode := Bit × Bit
abbrev Qubit := Matrix Bit Bit ℂ
abbrev TwoMode := Matrix Mode Mode ℂ

def lambda : ℝ := Real.sqrt (2 / 3)
def floor₁ : ℝ := (1 - lambda) / 12

private theorem lambda_sq : lambda ^ 2 = 2 / 3 :=
  Real.sq_sqrt (by norm_num)

private theorem lambda_pos : 0 < lambda :=
  Real.sqrt_pos.2 (by norm_num)

theorem floor_nonneg : 0 ≤ floor₁ := by
  have := lambda_sq
  have := lambda_pos
  unfold floor₁
  nlinarith

def Λ (X : Qubit) : Qubit := fun i j =>
  if i = j then (5 / 6 : ℂ) * X i j + (1 / 6 : ℂ) * X i.rev j.rev
  else (lambda : ℂ) * X i j

def localMap : MatrixMap Bit Bit ℂ where
  toFun := Λ
  map_add' X Y := by
    ext i j
    by_cases h : i = j <;> simp [Λ, h] <;> ring
  map_smul' c X := by
    ext i j
    by_cases h : i = j <;> simp [Λ, h] <;> ring

private def signW (i : Mode) : ℂ := if i = (1, 0) then -1 else 1

/-- Lexicographic order is 00, 01, 10, 11. -/
def W : TwoMode := diagonal signW

def A₁ : MatrixMap Mode Mode ℂ :=
  (MatrixMap.kron localMap LinearMap.id).comp
    ((MatrixMap.conj W).comp ((MatrixMap.kron LinearMap.id localMap).comp
      (MatrixMap.conj W)))

private theorem conjW_apply (X : TwoMode) (i j : Mode) :
    MatrixMap.conj W X i j = signW i * X i j * signW j := by
  have hW : Wᴴ = W := by
    ext x y
    by_cases h : x = y
    · subst y
      by_cases h : x = (1, 0) <;> simp [W, signW, h, Matrix.conjTranspose_apply]
    · simp [W, Matrix.conjTranspose_apply, diagonal_apply, h, Ne.symm h]
  rw [MatrixMap.conj_apply, hW]
  unfold W
  rw [mul_diagonal, diagonal_mul]

private theorem left_apply (X : TwoMode) (i j k l : Bit) :
    MatrixMap.kron localMap LinearMap.id X (i,k) (j,l) =
      if i = j then (5 / 6 : ℂ) * X (i,k) (j,l) + (1 / 6 : ℂ) * X (i.rev,k) (j.rev,l)
      else (lambda : ℂ) * X (i,k) (j,l) := by
  rw [MatrixMap.kron_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_two, localMap, Λ, Matrix.single_apply, Fin.rev,
      Fin.isValue, -one_div] <;> ring

private theorem right_apply (X : TwoMode) (i j k l : Bit) :
    MatrixMap.kron LinearMap.id localMap X (i,k) (j,l) =
      if k = l then (5 / 6 : ℂ) * X (i,k) (j,l) + (1 / 6 : ℂ) * X (i,k.rev) (j,l.rev)
      else (lambda : ℂ) * X (i,k) (j,l) := by
  rw [MatrixMap.kron_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_two, localMap, Λ, Matrix.single_apply, Fin.rev,
      Fin.isValue, -one_div] <;> ring

private theorem lambda_complex_sq : (lambda : ℂ) * (lambda : ℂ) = 2 / 3 := by
  rw [← Complex.ofReal_mul, show lambda * lambda = 2 / 3 by simpa [pow_two] using lambda_sq]
  push_cast
  rfl

/-- The two parity summands, with internal order 00,11 and 01,10 respectively. -/
def parity : Bit ⊕ Bit ≃ Mode where
  toFun := Sum.elim ![(0,0), (1,1)] ![(0,1), (1,0)]
  invFun x := if x.1 = x.2 then .inl x.1 else .inr x.1
  left_inv := by rintro (i | i) <;> fin_cases i <;> decide
  right_inv := by rintro ⟨i,j⟩; fin_cases i <;> fin_cases j <;> decide

/-- J is the real matrix representing the antilinear mate on a parity summand. -/
def J : Qubit := !![0,-1;1,0]

def mate (C : Qubit) : Qubit :=
  J * C.map (starRingEnd ℂ) * Jᴴ

theorem mate_entries (C : Qubit) :
    mate C = !![star (C 1 1), -star (C 1 0); -star (C 0 1), star (C 0 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mate, J, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

def parityEven (D B : Qubit) : Qubit :=
  (2 / 3 : ℂ) • D + ((D.trace + 5 * B.trace) / 36) • (1 : Qubit)

def parityOdd (D B : Qubit) : Qubit :=
  (2 / 3 : ℂ) • B + ((5 * D.trace + B.trace) / 36) • (1 : Qubit)

def parityCross (C : Qubit) : Qubit :=
  (lambda : ℂ) • ((5 / 6 : ℂ) • C + (1 / 6 : ℂ) • mate C)

theorem A₁_apply (X : TwoMode) (i j k l : Bit) :
    A₁ X (i,k) (j,l) =
      if i = j then
        if k = l then
          (25 / 36 : ℂ) * X (i,k) (j,l) +
          (5 / 36 : ℂ) * X (i,k.rev) (j,l.rev) +
          (5 / 36 : ℂ) * X (i.rev,k) (j.rev,l) +
          (1 / 36 : ℂ) * X (i.rev,k.rev) (j.rev,l.rev)
        else (lambda : ℂ) * ((5 / 6 : ℂ) * X (i,k) (j,l) +
          (1 / 6 : ℂ) * X (i.rev,k) (j.rev,l))
      else if k = l then (lambda : ℂ) * ((5 / 6 : ℂ) * X (i,k) (j,l) -
          (1 / 6 : ℂ) * X (i,k.rev) (j,l.rev))
        else (2 / 3 : ℂ) * X (i,k) (j,l) := by
  simp only [A₁, LinearMap.comp_apply, left_apply, right_apply, conjW_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [signW, Fin.rev, ← mul_assoc, lambda_complex_sq, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

set_option maxHeartbeats 2000000 in
theorem parity_formula (X : TwoMode) (D B C : Qubit)
    (hX : X.submatrix parity parity = fromBlocks D C Cᴴ B) :
    (A₁ X).submatrix parity parity =
      fromBlocks (parityEven D B) (parityCross C) (parityCross C)ᴴ (parityOdd D B) := by
  classical
  have h5 : starRingEnd ℂ (5 : ℂ) = 5 := Complex.conj_ofNat 5
  have h6 : starRingEnd ℂ (6 : ℂ) = 6 := Complex.conj_ofNat 6
  have hEntry (i j : Bit ⊕ Bit) :
      X (parity i) (parity j) = fromBlocks D C Cᴴ B i j :=
    congrFun (congrFun hX i) j
  have h00_00 := (show X (0,0) (0,0) = D 0 0 from hEntry (.inl 0) (.inl 0))
  have h00_11 := (show X (0,0) (1,1) = D 0 1 from hEntry (.inl 0) (.inl 1))
  have h00_01 := (show X (0,0) (0,1) = C 0 0 from hEntry (.inl 0) (.inr 0))
  have h00_10 := (show X (0,0) (1,0) = C 0 1 from hEntry (.inl 0) (.inr 1))
  have h11_00 := (show X (1,1) (0,0) = D 1 0 from hEntry (.inl 1) (.inl 0))
  have h11_11 := (show X (1,1) (1,1) = D 1 1 from hEntry (.inl 1) (.inl 1))
  have h11_01 := (show X (1,1) (0,1) = C 1 0 from hEntry (.inl 1) (.inr 0))
  have h11_10 := (show X (1,1) (1,0) = C 1 1 from hEntry (.inl 1) (.inr 1))
  have h01_00 := (show X (0,1) (0,0) = Cᴴ 0 0 from hEntry (.inr 0) (.inl 0))
  have h01_11 := (show X (0,1) (1,1) = Cᴴ 0 1 from hEntry (.inr 0) (.inl 1))
  have h01_01 := (show X (0,1) (0,1) = B 0 0 from hEntry (.inr 0) (.inr 0))
  have h01_10 := (show X (0,1) (1,0) = B 0 1 from hEntry (.inr 0) (.inr 1))
  have h10_00 := (show X (1,0) (0,0) = Cᴴ 1 0 from hEntry (.inr 1) (.inl 0))
  have h10_11 := (show X (1,0) (1,1) = Cᴴ 1 1 from hEntry (.inr 1) (.inl 1))
  have h10_01 := (show X (1,0) (0,1) = B 1 0 from hEntry (.inr 1) (.inr 0))
  have h10_10 := (show X (1,0) (1,0) = B 1 1 from hEntry (.inr 1) (.inr 1))
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.submatrix_apply] <;>
    dsimp [parity] <;>
    rw [A₁_apply] <;>
    norm_num [parityEven, parityOdd, parityCross, mate_entries, Matrix.trace,
      Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.rev, h00_00, h00_11, h00_01, h00_10, h11_00, h11_11, h11_01, h11_10, h01_00, h01_11, h01_01, h01_10, h10_00, h10_11, h10_01, h10_10,
      h5, h6,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

#print axioms A₁_apply
#print axioms parity_formula

end WuRankOneEndpointFloor
