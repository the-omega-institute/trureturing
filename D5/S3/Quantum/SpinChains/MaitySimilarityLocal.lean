/- GID: D5/S3/Quantum/SpinChains/MaitySimilarityLocal
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/MaitySimilarityLocal
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact local bond certificate for removal of orthogonal fragmentation. -/

import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.NormNum

/-!
The two-site spin-1 witness for issue #38281 and arXiv:2611.39620v1, §V.
The site basis is indexed by 0, 1, 2 and the bond basis is ordered
00, 01, 02, 10, 11, 12, 20, 21, 22. The adjoint is the conjugate transpose
in this fixed basis.
-/

open Matrix Polynomial
open scoped Matrix Kronecker BigOperators

namespace D5.S3.Quantum.SpinChains.MaitySimilarity

section MatrixAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

private def conjugation (X Y : Matrix n n ℂ)
    (hXY : X * Y = 1) (hYX : Y * X = 1) : Matrix n n ℂ →ₐ[ℂ] Matrix n n ℂ where
  toFun B := X * B * Y
  map_one' := by simpa using hXY
  map_mul' B C := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y X, hYX, one_mul]
  map_zero' := by simp
  map_add' B C := by rw [mul_add, add_mul]
  commutes' z := by
    simp [Algebra.algebraMap_eq_smul_one, hXY]

private theorem diagonal_aeval (d : n → ℂ) (p : ℂ[X]) :
    aeval (diagonal d) p = diagonal (fun i => p.eval (d i)) := by
  rw [show diagonal d = diagonalAlgHom ℂ d from rfl, aeval_algHom_apply]
  apply congrArg diagonal
  funext i
  exact (aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : n => ℂ) i) d p).symm.trans
    (Polynomial.aeval_def _ _)

private theorem aeval_mem_of_mem (A : StarSubalgebra ℂ (Matrix n n ℂ))
    {B : Matrix n n ℂ} (hB : B ∈ A) (p : ℂ[X]) : aeval B p ∈ A := by
  let b : A := ⟨B, hB⟩
  rw [show B = A.toSubalgebra.val b from rfl, aeval_algHom_apply]
  exact (aeval b p).property

private theorem aeval_lagrange (d : n → ℂ) (hd : Function.Injective d)
    (X Y : Matrix n n ℂ) (hXY : X * Y = 1) (hYX : Y * X = 1) (i : n) :
    aeval (X * diagonal d * Y) (Lagrange.basis Finset.univ d i) =
      X * single i i 1 * Y := by
  rw [show X * diagonal d * Y = conjugation X Y hXY hYX (diagonal d) from rfl,
    aeval_algHom_apply, diagonal_aeval]
  have h : diagonal (fun j => (Lagrange.basis Finset.univ d i).eval (d j)) =
      (single i i 1 : Matrix n n ℂ) := by
    ext j k
    by_cases hij : i = j
    · subst j
      simp [diagonal_apply, single_apply, Lagrange.eval_basis_self hd.injOn (Finset.mem_univ i)]
    · have hz := Lagrange.eval_basis_of_ne (v := d) hij (Finset.mem_univ j)
      simp [diagonal_apply, hz, hij]
  change X * _ * Y = _
  rw [h]

private def outer (v w : n → ℂ) : Matrix n n ℂ :=
  vecMulVec v (star w)

omit [DecidableEq n] in
private theorem outer_mul (u v w z : n → ℂ) :
    outer u v * outer w z = (star v ⬝ᵥ w) • outer u z := by
  rw [outer, outer, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rfl

omit [Fintype n] [DecidableEq n] in
private theorem outer_adjoint (v w : n → ℂ) : (outer v w)ᴴ = outer w v := by
  ext i j
  change star (v j * star (w i)) = w i * star (v j)
  rw [star_mul, star_star]

private theorem mul_single_eq_vecMulVec (V U : Matrix n n ℂ) (i j : n) :
    V * single i j 1 * U = vecMulVec (V.col i) (U.row j) := by
  have h : (single i j 1 : Matrix n n ℂ) = vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    ext a b
    by_cases hai : i = a <;> by_cases hbj : j = b <;>
      simp [vecMulVec_apply, hai, hbj, Ne.symm]
  rw [h, mul_vecMulVec, vecMulVec_mul, mulVec_single_one, single_one_vecMul]

private theorem column_dual (V U : Matrix n n ℂ) (i j : n) :
    V * single i j 1 * U = outer (V.col i) (Uᴴ.col j) := by
  rw [mul_single_eq_vecMulVec, outer]
  congr 1
  funext a
  change U j a = star (star (U j a))
  rw [star_star]

omit [DecidableEq n] in
private theorem four_projectors (v w : n → n → ℂ) (o i j : n) :
    (outer (v i) (w i))ᴴ * outer (v o) (w o) *
        (outer (v o) (w o))ᴴ * outer (v j) (w j) =
      ((star (v i) ⬝ᵥ v o) * (star (w o) ⬝ᵥ w o) * (star (v o) ⬝ᵥ v j)) •
        outer (w i) (w j) := by
  rw [outer_adjoint, outer_adjoint, outer_mul, Matrix.smul_mul, outer_mul,
    Matrix.smul_mul, Matrix.smul_mul, outer_mul, smul_smul, smul_smul, mul_assoc]

private theorem full_of_dual_outer (A : StarSubalgebra ℂ (Matrix n n ℂ))
    (V U : Matrix n n ℂ) (hVU : V * U = 1)
    (h : ∀ i j, outer (Uᴴ.col i) (Uᴴ.col j) ∈ A) : A = ⊤ := by
  apply top_unique
  intro B _
  have hdecomp : B = Uᴴ * (Vᴴ * B * V) * U := by
    have hUV : Uᴴ * Vᴴ = 1 := by rw [← conjTranspose_mul, hVU, conjTranspose_one]
    simp only [Matrix.mul_assoc]
    rw [hVU, mul_one, ← Matrix.mul_assoc Uᴴ Vᴴ, hUV, one_mul]
  rw [hdecomp, matrix_eq_sum_single (Vᴴ * B * V), Finset.mul_sum, Finset.sum_mul]
  apply sum_mem
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_mem
  intro j _
  have hsingle : single i j ((Vᴴ * B * V) i j) =
      (Vᴴ * B * V) i j • (single i j 1 : Matrix n n ℂ) := by
    ext a b
    by_cases hai : a = i <;> by_cases hbj : b = j <;>
      simp [single_apply, Matrix.smul_apply, hai, hbj]
  rw [hsingle, Matrix.mul_smul, Matrix.smul_mul, column_dual]
  exact A.smul_mem (h i j) _

end MatrixAlgebra

abbrev Site := Fin 3
abbrev Bond := Fin 9
abbrev M (R : Type) := Matrix Bond Bond R

private noncomputable def complexMatrix {n : Type*} (A : Matrix n n ℚ) : Matrix n n ℂ :=
  A.map (Rat.castHom ℂ)

private theorem complexMatrix_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℚ) :
    complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
  (Rat.castHom ℂ).mapMatrix.map_mul A B

private theorem complexMatrix_one {n : Type*} [Fintype n] [DecidableEq n] :
    complexMatrix (1 : Matrix n n ℚ) = 1 :=
  (Rat.castHom ℂ).mapMatrix.map_one

private theorem star_rat (r : ℚ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, ← Complex.ofReal_ratCast, Complex.conj_ofReal]

private theorem complexMatrix_transpose {n : Type*} (A : Matrix n n ℚ) :
    (complexMatrix A)ᴴ = complexMatrix Aᵀ := by
  ext i j
  exact star_rat (A j i)

def tensor {R : Type} [Mul R] (A B : Matrix Site Site R) : M R :=
  reindex (finProdFinEquiv (m := 3) (n := 3)) finProdFinEquiv (A ⊗ₖ B)

private theorem complexMatrix_tensor (A B : Matrix Site Site ℚ) :
    complexMatrix (tensor A B) = tensor (complexMatrix A) (complexMatrix B) := by
  ext i j
  exact map_mul (Rat.castHom ℂ) _ _

private def gQ : Matrix Site Site ℚ := !![1,1,1; 0,1,0; 0,0,1]
private def gInvQ : Matrix Site Site ℚ := !![1,-1,-1; 0,1,0; 0,0,1]
private def hQ : M ℚ :=
  diagonal ![1,3,7,15,1,31,63,127,255] - single 0 4 1 - single 4 0 1
private def qQ : Matrix Site Site ℚ := single 2 2 1
private def xQ : M ℚ :=
  !![1, 1,0,0,0,0,0,0,0;
     0, 0,1,0,0,0,0,0,0;
     0, 0,0,1,0,0,0,0,0;
     0, 0,0,0,1,0,0,0,0;
     1,-1,0,0,0,0,0,0,0;
     0, 0,0,0,0,1,0,0,0;
     0, 0,0,0,0,0,1,0,0;
     0, 0,0,0,0,0,0,1,0;
     0, 0,0,0,0,0,0,0,1]
private def yQ : M ℚ :=
  diagonal ![1/2,1/2,1,1,1,1,1,1,1] * xQᵀ
private def eigenQ : Bond → ℚ := ![0,2,3,7,15,31,63,127,255]

noncomputable def G : Matrix Site Site ℂ := complexMatrix gQ
noncomputable def GInv : Matrix Site Site ℂ := complexMatrix gInvQ
noncomputable def h : M ℂ := complexMatrix hQ
noncomputable def transformed : M ℂ := tensor G G * h * tensor GInv GInv

noncomputable def siteTwo : Matrix Site Site ℂ := complexMatrix qQ
noncomputable def qLeft : M ℂ := tensor siteTwo 1
noncomputable def qRight : M ℂ := tensor 1 siteTwo

private noncomputable def X : M ℂ := complexMatrix xQ
private noncomputable def Y : M ℂ := complexMatrix yQ
private noncomputable def eigenvalues (i : Bond) : ℂ := eigenQ i
private noncomputable def eigenPolynomial (i : Bond) : ℂ[X] := Lagrange.basis Finset.univ eigenvalues i
private noncomputable def spectralProjector (B : M ℂ) (i : Bond) : M ℂ := aeval B (eigenPolynomial i)

private noncomputable def V : M ℂ := tensor G G * X
private noncomputable def U : M ℂ := Y * tensor GInv GInv
private noncomputable def v (i : Bond) : Bond → ℂ := V.col i
private noncomputable def w (i : Bond) : Bond → ℂ := Uᴴ.col i
private def cQ : Bond → ℚ := ![7,-3,3,2,3,3,2,3,2]
private noncomputable def c (i : Bond) : ℂ := cQ i

noncomputable def bondAlgebra (B : M ℂ) : StarSubalgebra ℂ (M ℂ) :=
  StarAlgebra.adjoin ℂ {B}

/- The closed rational arithmetic is reduced by the kernel. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 0

private theorem gQ_inv : gQ * gInvQ = 1 := by decide +kernel
private theorem gInvQ_inv : gInvQ * gQ = 1 := by decide +kernel
private theorem xQ_inv : xQ * yQ = 1 := by decide +kernel
private theorem yQ_inv : yQ * xQ = 1 := by decide +kernel
private theorem hQ_diagonalized : hQ = xQ * diagonal eigenQ * yQ := by decide +kernel
private theorem hQ_symmetric : hQᵀ = hQ := by decide +kernel

theorem g_inverse : G * GInv = 1 ∧ GInv * G = 1 := by
  simp only [G, GInv, ← complexMatrix_mul, gQ_inv, gInvQ_inv, complexMatrix_one, and_self]

private theorem xy_inverse : X * Y = 1 ∧ Y * X = 1 := by
  simp only [X, Y, ← complexMatrix_mul, xQ_inv, yQ_inv, complexMatrix_one, and_self]

private theorem tensor_mul (A B C D : Matrix Site Site ℂ) :
    tensor A B * tensor C D = tensor (A * C) (B * D) := by
  change reindexAlgEquiv ℂ ℂ finProdFinEquiv (A ⊗ₖ B) *
    reindexAlgEquiv ℂ ℂ finProdFinEquiv (C ⊗ₖ D) = _
  rw [← map_mul, ← mul_kronecker_mul]
  rfl

theorem tensor_one : tensor (1 : Matrix Site Site ℂ) 1 = 1 := by
  change reindexAlgEquiv ℂ ℂ finProdFinEquiv _ = _
  rw [one_kronecker_one, map_one]

private theorem similarity_inverse :
    tensor G G * tensor GInv GInv = 1 ∧ tensor GInv GInv * tensor G G = 1 := by
  rw [tensor_mul, tensor_mul, g_inverse.1, g_inverse.2, tensor_one]
  exact ⟨rfl, rfl⟩

private theorem dual_basis_inverse : V * U = 1 ∧ U * V = 1 := by
  constructor
  · unfold V U
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (tensor G G) X Y, xy_inverse.1, mul_one,
      similarity_inverse.1]
  · unfold V U
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Y (tensor GInv GInv) (tensor G G),
      similarity_inverse.2, mul_one, xy_inverse.2]

theorem original_hermitian : hᴴ = h := by
  rw [h, complexMatrix_transpose, hQ_symmetric]

private theorem eigenvalues_injective : Function.Injective eigenvalues := by
  have hh : ∀ i j : Bond, eigenQ i = eigenQ j → i = j := by decide
  exact fun i j hij => hh i j (Rat.cast_injective hij)

private theorem diagonalized : h = X * diagonal eigenvalues * Y := by
  rw [h, hQ_diagonalized, complexMatrix_mul, complexMatrix_mul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst j
    simp [complexMatrix, eigenvalues]
  · simp [complexMatrix, hij]

private theorem transformed_diagonalized : transformed = V * diagonal eigenvalues * U := by
  simp only [transformed, V, U, Matrix.mul_assoc, diagonalized]

private theorem spectralProjector_mem (B : M ℂ) (i : Bond) :
    spectralProjector B i ∈ bondAlgebra B :=
  aeval_mem_of_mem _ (StarAlgebra.self_mem_adjoin_singleton ℂ B) _

private theorem original_projector (i : Bond) : spectralProjector h i = X * single i i 1 * Y := by
  unfold spectralProjector eigenPolynomial
  rw [diagonalized]
  exact aeval_lagrange eigenvalues eigenvalues_injective X Y xy_inverse.1 xy_inverse.2 i

private theorem transformed_projector (i : Bond) : spectralProjector transformed i = outer (v i) (w i) := by
  unfold spectralProjector eigenPolynomial
  rw [transformed_diagonalized, aeval_lagrange eigenvalues eigenvalues_injective V U
    dual_basis_inverse.1 dual_basis_inverse.2, column_dual]
  rfl


private theorem complexMatrix_add {n : Type*} (A B : Matrix n n ℚ) :
    complexMatrix (A + B) = complexMatrix A + complexMatrix B := by
  ext i j
  exact map_add (Rat.castHom ℂ) _ _

private theorem complexMatrix_single {n : Type*} [DecidableEq n] (i j : n) :
    complexMatrix (single i j 1) = single i j 1 := by
  ext a b
  by_cases hab : i = a ∧ j = b <;>
    simp [complexMatrix, hab]

theorem siteTwo_eq_single : siteTwo = single 2 2 1 :=
  complexMatrix_single 2 2

private def qLeftQ : M ℚ := tensor qQ 1
private def qRightQ : M ℚ := tensor 1 qQ

private theorem qLeft_cast : complexMatrix qLeftQ = qLeft := by
  rw [qLeftQ, complexMatrix_tensor, complexMatrix_one]
  rfl
private theorem qRight_cast : complexMatrix qRightQ = qRight := by
  rw [qRightQ, complexMatrix_tensor, complexMatrix_one]
  rfl

private theorem left_spectral_sumQ :
    qLeftQ = xQ * single 6 6 1 * yQ + xQ * single 7 7 1 * yQ +
      xQ * single 8 8 1 * yQ := by decide +kernel

private theorem right_spectral_sumQ :
    qRightQ = xQ * single 3 3 1 * yQ + xQ * single 5 5 1 * yQ +
      xQ * single 8 8 1 * yQ := by decide +kernel

private theorem left_spectral_sum :
    qLeft = spectralProjector h 6 + spectralProjector h 7 + spectralProjector h 8 := by
  rw [← qLeft_cast, left_spectral_sumQ]
  simp only [complexMatrix_add, complexMatrix_mul, complexMatrix_single, original_projector, X, Y]

private theorem right_spectral_sum :
    qRight = spectralProjector h 3 + spectralProjector h 5 + spectralProjector h 8 := by
  rw [← qRight_cast, right_spectral_sumQ]
  simp only [complexMatrix_add, complexMatrix_mul, complexMatrix_single, original_projector, X, Y]

private theorem central_of_commute (B Q : M ℂ) (hB : Bᴴ = B) (hQ : B * Q = Q * B) :
    ∀ C ∈ bondAlgebra B, C * Q = Q * C := by
  have hmem : Q ∈ StarSubalgebra.centralizer ℂ ({B} : Set (M ℂ)) := by
    apply (StarSubalgebra.mem_centralizer_iff ℂ).2
    intro g hg
    have hgb : g = B := Set.mem_singleton_iff.mp hg
    subst g
    exact ⟨hQ, by rwa [star_eq_conjTranspose, hB]⟩
  intro C hC
  have hC' := StarAlgebra.adjoin_le_centralizer_centralizer ℂ ({B} : Set (M ℂ)) hC
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hC' Q hmem).1.symm

/-- An orthogonal projector in the center of the original two-site bond algebra. -/
def CentralProjector (Q : M ℂ) : Prop :=
  Q ∈ bondAlgebra h ∧ Qᴴ = Q ∧ Q * Q = Q ∧ ∀ B ∈ bondAlgebra h, B * Q = Q * B

private theorem original_central_projector (Q : M ℚ) (hMem : complexMatrix Q ∈ bondAlgebra h)
    (hSelf : Qᵀ = Q) (hSq : Q * Q = Q) (hComm : hQ * Q = Q * hQ) :
    CentralProjector (complexMatrix Q) := by
  refine ⟨hMem, ?_, ?_, central_of_commute h _ original_hermitian ?_⟩
  · rw [complexMatrix_transpose, hSelf]
  · rw [← complexMatrix_mul, hSq]
  · rw [h, ← complexMatrix_mul, ← complexMatrix_mul, hComm]

theorem original_left_central :
    qLeft ∈ bondAlgebra h ∧ qLeftᴴ = qLeft ∧ qLeft * qLeft = qLeft ∧
      ∀ B ∈ bondAlgebra h, B * qLeft = qLeft * B := by
  rw [← qLeft_cast]
  refine original_central_projector qLeftQ ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [qLeft_cast, left_spectral_sum]
  exact (bondAlgebra h).add_mem ((bondAlgebra h).add_mem
    (spectralProjector_mem h 6) (spectralProjector_mem h 7)) (spectralProjector_mem h 8)

theorem original_right_central :
    qRight ∈ bondAlgebra h ∧ qRightᴴ = qRight ∧ qRight * qRight = qRight ∧
      ∀ B ∈ bondAlgebra h, B * qRight = qRight * B := by
  rw [← qRight_cast]
  refine original_central_projector qRightQ ?_ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [qRight_cast, right_spectral_sum]
  exact (bondAlgebra h).add_mem ((bondAlgebra h).add_mem
    (spectralProjector_mem h 3) (spectralProjector_mem h 5)) (spectralProjector_mem h 8)

private def vQ : M ℚ := tensor gQ gQ * xQ
private def uQ : M ℚ := yQ * tensor gInvQ gInvQ

private theorem V_cast : complexMatrix vQ = V := by
  rw [vQ, complexMatrix_mul, complexMatrix_tensor]
  rfl
private theorem U_cast : complexMatrix uQ = U := by
  rw [uQ, complexMatrix_mul, complexMatrix_tensor]
  rfl

private theorem v_cast (i : Bond) : v i = fun a => (vQ a i : ℂ) := by
  rw [v, ← V_cast]
  rfl
private theorem w_cast (i : Bond) : w i = fun a => (uQ i a : ℂ) := by
  rw [w, ← U_cast, complexMatrix_transpose]
  rfl

private theorem c_cast (i : Bond) : c i = (cQ i : ℂ) := rfl

private theorem dot_rat (a b : Bond → ℚ) :
    (star (fun k => (a k : ℂ)) ⬝ᵥ (fun k => (b k : ℂ))) = ((a ⬝ᵥ b : ℚ) : ℂ) := by
  have ha : star (fun k => (a k : ℂ)) = fun k => (a k : ℂ) := funext fun k => star_rat (a k)
  rw [ha]
  exact ((Rat.castHom ℂ).map_dotProduct a b).symm

private theorem overlapQ (i : Bond) : vQ.col 0 ⬝ᵥ vQ.col i = cQ i := by
  have hc : (fun k : Bond => vQ.col 0 ⬝ᵥ vQ.col k) = cQ := by decide +kernel
  exact congrFun hc i

private theorem overlap (i : Bond) : star (v 0) ⬝ᵥ v i = c i := by
  rw [v_cast, v_cast, dot_rat, c_cast]
  exact congrArg (Rat.castHom ℂ) (overlapQ i)

private theorem overlap_reverse (i : Bond) : star (v i) ⬝ᵥ v 0 = c i := by
  rw [v_cast, v_cast, dot_rat, dotProduct_comm, c_cast]
  exact congrArg (Rat.castHom ℂ) (overlapQ i)

private theorem overlap_ne_zero (i : Bond) : c i ≠ 0 := by
  have hc : ∀ k : Fin 9, cQ k ≠ 0 := by decide +kernel
  exact (Rat.cast_ne_zero).2 (hc i)

private theorem dual_zero_norm : star (w 0) ⬝ᵥ w 0 = 3 := by
  have hw : uQ.row 0 ⬝ᵥ uQ.row 0 = (3 : ℚ) := by decide +kernel
  rw [w_cast, dot_rat]
  change ((uQ.row 0 ⬝ᵥ uQ.row 0 : ℚ) : ℂ) = 3
  rw [hw]
  norm_num

private theorem four_projector_identity (i j : Bond) :
    (spectralProjector transformed i)ᴴ * spectralProjector transformed 0 *
        (spectralProjector transformed 0)ᴴ * spectralProjector transformed j =
      (3 * c i * c j) • outer (w i) (w j) := by
  simp only [transformed_projector]
  rw [four_projectors v w 0 i j, overlap_reverse, dual_zero_norm, overlap, mul_comm (c i) 3]

private theorem dual_outer_mem (i j : Bond) : outer (w i) (w j) ∈ bondAlgebra transformed := by
  let A := bondAlgebra transformed
  let t := 3 * c i * c j
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (overlap_ne_zero i)) (overlap_ne_zero j)
  have hi := spectralProjector_mem transformed i
  have hj := spectralProjector_mem transformed j
  have h0 := spectralProjector_mem transformed 0
  have hiStar : star (spectralProjector transformed i) ∈ A := A.star_mem' hi
  have h0Star : star (spectralProjector transformed 0) ∈ A := A.star_mem' h0
  have hm := A.mul_mem (A.mul_mem (A.mul_mem hiStar h0) h0Star) hj
  change (spectralProjector transformed i)ᴴ * spectralProjector transformed 0 *
      (spectralProjector transformed 0)ᴴ * spectralProjector transformed j ∈ A at hm
  rw [four_projector_identity] at hm
  change t • outer (w i) (w j) ∈ A at hm
  have hs := A.smul_mem hm t⁻¹
  rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at hs

theorem transformed_bond_algebra : bondAlgebra transformed = ⊤ :=
  full_of_dual_outer (bondAlgebra transformed) V U dual_basis_inverse.1 dual_outer_mem

end D5.S3.Quantum.SpinChains.MaitySimilarity
