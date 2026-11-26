import D5.S3.Quantum.Measurement.WuGibbsThreeCopyDiscrimination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import OmegaBuild.Commands

/-!
# Three-copy obstruction at central priors

The Dicke vectors are sums, in weight order. Their Gram matrix is
`diag(1,3,3,1)`. The calculation follows `general-proof.txt` and
`general-replay.py` in the Wu Gibbs central-priors research directory.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace D5.S3.Quantum.Measurement.WuGibbsCentralPriorObstruction

open _root_.Matrix
open scoped BigOperators Kronecker
open D5.S3.Quantum.Measurement.WuGibbsThreeCopyDiscrimination (Qubits threeCopy)

abbrev DickeMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- Gram matrix of the unnormalized Dicke vectors in weight order. -/
def dickeGram : DickeMatrix := Matrix.diagonal ![1, 3, 3, 1]

private def weightedEntries (a p c s d q g e r j : ℝ) : DickeMatrix :=
  !![a, 3*p, 3*c, s; p, d, q, g; c, q, e, r; s, 3*g, 3*r, j]

/-- The three-copy decision block in the unnormalized Dicke basis. -/
def dickeDecision (x z t : ℝ) : DickeMatrix :=
  let b := 1 - z ^ 2
  let m := 1 + z
  let n := 1 - z
  weightedEntries (t*m^3) (x*m^2) (t*x^2*m) (x^3)
    (t*m*(2*x^2+b)) (x*(x^2+2*b)) (t*x^2*n)
    (t*n*(2*x^2+b)) (x*n^2) (t*n^3)

/-- Singlet entries recovered from the Dicke block for a locally
transpose-invariant, permutation-symmetric operator. -/
def singletFromDicke (S : DickeMatrix) : Matrix (Fin 2) (Fin 2) ℝ :=
  let off := (S 1 2 - 3*S 0 3)/2
  !![S 1 1 - S 0 2, off; off, S 2 2 - 3*S 1 3]

/-- The traceless part of the first-site decision block on the last-two-site singlet. -/
def singletDirection (x z t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![t*z, x; x, -t*z]

/-- Columns are sums of bit strings of each of the four Hamming weights. -/
def dickeFrame : Matrix Qubits (Fin 4) ℝ :=
  fun i k => if i.1.val + i.2.1.val + i.2.2.val = k.val then 1 else 0

/-- Columns are the first-site kets tensored with the last-two-site singlet
`|01⟩ - |10⟩`. -/
def singletFrame : Matrix Qubits (Fin 2) ℝ :=
  fun i k => if i.1 = k then
    (if i.2 = (0, 1) then 1 else if i.2 = (1, 0) then -1 else 0)
  else 0

/-- The weights arise from the tensor-basis inner product. -/
theorem dickeFrame_gram : dickeFrameᵀ * dickeFrame = dickeGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dickeFrame, dickeGram, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private def realQubit (x z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1+z, x; x, 1-z]

private def realThreeCopy (x z : ℝ) : Matrix Qubits Qubits ℝ :=
  realQubit x z ⊗ₖ (realQubit x z ⊗ₖ realQubit x z)

/-- The real decision operator with the normalization of the Dicke block.
The two unnormalized one-site matrices each carry a factor of two
relative to the density matrices. -/
def decision (x z t : ℝ) : Matrix Qubits Qubits ℝ :=
  ((1+t)/2) • realThreeCopy x z - ((1-t)/2) • realThreeCopy (-x) z

private theorem realQubit_qubit (x z : ℝ) (i j : Fin 2) :
    (realQubit x z i j : ℂ) =
      2 * WuGibbsThreeCopyDiscrimination.qubit x z i j := by
  have two_mul_half (r : ℝ) : (r : ℂ) = 2 * ((r / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  fin_cases i <;> fin_cases j
  · exact two_mul_half (1+z)
  · exact two_mul_half x
  · exact two_mul_half x
  · exact two_mul_half (1-z)

/-- Identify the real operator with the scaled weighted difference of the
existing three-copy density matrices. -/
theorem decision_complex (x z t : ℝ) :
    (decision x z t).map Complex.ofReal =
      (4*(1+t) : ℂ) • threeCopy x z - (4*(1-t) : ℂ) • threeCopy (-x) z := by
  ext i j
  simp only [decision, realThreeCopy, threeCopy, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    realQubit_qubit]
  norm_num <;> ring

set_option maxHeartbeats 2500000 in
/-- The weighted difference preserves both the Dicke and the singlet frames. -/
theorem decision_blocks (x z t : ℝ) :
    decision x z t * dickeFrame = dickeFrame * dickeDecision x z t ∧
    decision x z t * singletFrame =
      singletFrame * ((1-z^2-x^2) • (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        singletDirection x z t)) := by
  constructor
  · ext i k
    rcases i with ⟨i₁, i₂, i₃⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> fin_cases k <;>
      norm_num [decision, realThreeCopy, realQubit, dickeFrame, dickeDecision,
        weightedEntries, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_succ, smul_eq_mul] <;> ring
  · ext i k
    rcases i with ⟨i₁, i₂, i₃⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> fin_cases k <;>
      norm_num [decision, realThreeCopy, realQubit, singletFrame, singletDirection,
        Matrix.mul_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_mul] <;> ring

set_option maxHeartbeats 3500000 in
/-- The singlet formula follows from symmetry under the two adjacent swaps
and transpose at the first site. The factor of one half normalizes the singlet. -/
theorem singletFromDicke_eq_compression (H : Matrix Qubits Qubits ℝ) (S : DickeMatrix)
    (hS : H * dickeFrame = dickeFrame * S)
    (hsymm : ∀ i j, H i j = H j i)
    (hswap12 : ∀ i j : Qubits,
      H (i.2.1,i.1,i.2.2) (j.2.1,j.1,j.2.2) = H i j)
    (hswap23 : ∀ i j : Qubits,
      H (i.1,i.2.2,i.2.1) (j.1,j.2.2,j.2.1) = H i j)
    (htranspose : ∀ i j : Qubits, H (j.1,i.2) (i.1,j.2) = H i j) :
    singletFromDicke S = (1/2 : ℝ) • (singletFrameᵀ * H * singletFrame) := by
  have hswap13 (i j : Qubits) :
      H (i.2.2,i.2.1,i.1) (j.2.2,j.2.1,j.1) = H i j := by
    calc
      _ = H (i.2.1,i.2.2,i.1) (j.2.1,j.2.2,j.1) :=
        hswap12 (i.2.1,i.2.2,i.1) (j.2.1,j.2.2,j.1)
      _ = H (i.2.1,i.1,i.2.2) (j.2.1,j.1,j.2.2) :=
        hswap23 (i.2.1,i.1,i.2.2) (j.2.1,j.1,j.2.2)
      _ = _ := hswap12 i j
  have ht₂ (i j : Qubits) :
      H (i.1,j.2.1,i.2.2) (j.1,i.2.1,j.2.2) = H i j := by
    calc
      _ = H (j.2.1,i.1,i.2.2) (i.2.1,j.1,j.2.2) :=
        (hswap12 (i.1,j.2.1,i.2.2) (j.1,i.2.1,j.2.2)).symm
      _ = H (i.2.1,i.1,i.2.2) (j.2.1,j.1,j.2.2) :=
        htranspose (i.2.1,i.1,i.2.2) (j.2.1,j.1,j.2.2)
      _ = _ := hswap12 i j
  have h14 : H (0,0,1) (1,0,0) = H (0,0,1) (0,1,0) := hswap12 (0,0,1) (0,1,0)
  have h03 : H (0,0,0) (0,1,1) = H (0,0,1) (0,1,0) :=
    (hsymm (0,0,0) (0,1,1)).trans (ht₂ (0,0,1) (0,1,0))
  have h05 : H (0,0,0) (1,0,1) = H (0,0,0) (0,1,1) := hswap12 (0,0,0) (0,1,1)
  have h06 : H (0,0,0) (1,1,0) = H (0,0,0) (1,0,1) := hswap23 (0,0,0) (1,0,1)
  have h56 : H (1,0,1) (1,1,0) = H (1,0,1) (0,1,1) := hswap13 (1,0,1) (0,1,1)
  have h53 : H (1,0,1) (0,1,1) = H (0,0,1) (1,1,1) :=
    (htranspose (1,0,1) (0,1,1)).symm
  have h13 : H (0,0,1) (0,1,1) = H (0,0,1) (1,0,1) := hswap12 (0,0,1) (1,0,1)
  have h16 : H (0,0,1) (1,1,0) = H (0,0,0) (1,1,1) := by
    calc
      _ = H (1,0,0) (0,1,1) := (hswap13 (0,0,1) (1,1,0)).symm
      _ = _ := (htranspose (1,0,0) (0,1,1)).symm
  have e11 := congrArg (fun M : Matrix Qubits (Fin 4) ℝ => M (0,0,1) 1) hS
  have e02 := congrArg (fun M : Matrix Qubits (Fin 4) ℝ => M (0,0,0) 2) hS
  have e22 := congrArg (fun M : Matrix Qubits (Fin 4) ℝ => M (1,0,1) 2) hS
  have e13 := congrArg (fun M : Matrix Qubits (Fin 4) ℝ => M (0,0,1) 3) hS
  have e12 := congrArg (fun M : Matrix Qubits (Fin 4) ℝ => M (0,0,1) 2) hS
  have e03 := congrArg (fun M : Matrix Qubits (Fin 4) ℝ => M (0,0,0) 3) hS
  norm_num [dickeFrame, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_succ] at e11 e02 e22 e13 e12 e03
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singletFromDicke, singletFrame, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, smul_eq_mul]
  · simp only [← e11, ← e02, h14, h06, h05, h03, hswap23 (0,0,1) (0,0,1),
      hsymm (0,1,0) (0,0,1)]
    ring
  · simp only [← e12, ← e03, h13, hswap23 (0,0,1) (1,1,0),
      hswap23 (0,0,1) (1,0,1), h16]
    ring
  · simp only [← e12, ← e03, h13, hsymm (1,0,1) (0,0,1), hsymm (1,1,0) (0,0,1),
      hsymm (1,0,1) (0,1,0), hsymm (1,1,0) (0,1,0),
      hswap23 (0,0,1) (1,1,0), hswap23 (0,0,1) (1,0,1), h16]
    ring
  · simp only [← e22, ← e13, hswap23 (1,0,1) (1,0,1), hsymm (1,1,0) (1,0,1), h56, h53]
    ring

private theorem weightedEntries_adjoint (a p c s d q g e r j : ℝ) :
    dickeGram * weightedEntries a p c s d q g e r j =
      (weightedEntries a p c s d q g e r j)ᵀ * dickeGram := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [dickeGram, weightedEntries, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply] <;> ring

private def residualEntries (a p c s g r j : ℝ) : DickeMatrix :=
  weightedEntries a p c s (3*c) (3*s) g (3*g) r j

private theorem residual_form (S : DickeMatrix)
    (hg : dickeGram * S = Sᵀ * dickeGram) (hφ : singletFromDicke S = 0) :
    S = residualEntries (S 0 0) (S 1 0) (S 2 0) (S 0 3) (S 1 3) (S 2 3) (S 3 3) := by
  have hw (i j : Fin 4) :
      (![1, 3, 3, 1] : Fin 4 → ℝ) i * S i j =
        S j i * (![1, 3, 3, 1] : Fin 4 → ℝ) j := by
    simpa only [dickeGram, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply] using congrArg (fun M : DickeMatrix => M i j) hg
  have h01 := hw 0 1
  have h02 := hw 0 2
  have h03 := hw 0 3
  have h12 := hw 1 2
  have h13 := hw 1 3
  have h23 := hw 2 3
  have hs00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hφ
  have hs01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hφ
  have hs11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) hφ
  norm_num [singletFromDicke] at h01 h02 h03 h12 h13 h23 hs00 hs01 hs11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [residualEntries, weightedEntries] <;> linarith

-- The three equations with a cubic pivot determine c, p and a in succession.
-- The following rows are the remaining equations with the pivot denominators cleared.
private def reducedRows (A P C S D U G E R J : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c : Fin 3 → ℝ := ![U-3*R, E-J, R]
  let p₀ : Fin 3 → ℝ := ![D-J, U, G]
  let a₀ : Fin 3 → ℝ := ![3*P, 3*C, S]
  let p (i : Fin 3) := S*p₀ i - 3*G*c i
  let a (i : Fin 3) := S^2*a₀ i - 3*G*p i - 3*R*S*c i
  let row₀ : Fin 3 → ℝ := ![S^4, 0, 0]
  let row₁ : Fin 3 → ℝ := ![3*C, S, 0]
  let row₂ : Fin 3 → ℝ := ![R-U, -G, 0]
  Matrix.of ![
    (fun i => P*a i + (D-A)*S*p i + (U-3*P)*S^2*c i - row₀ i),
    (fun i => C*a i + U*S*p i + (E-A)*S^2*c i - S^3*row₁ i),
    (fun i => C*p i + (U-P)*S*c i + S^2*row₂ i)]

private theorem residual_elimination (A P C S D U G E R J a p c g r j : ℝ)
    (hcomm : residualEntries a p c 0 g r j * weightedEntries A P C S D U G E R J =
      weightedEntries A P C S D U G E R J * residualEntries a p c 0 g r j) :
    (reducedRows A P C S D U G E R J) *ᵥ ![g, r, j] = 0 := by
  have h01 := congrArg (fun M : DickeMatrix => M 0 1) hcomm
  have h02 := congrArg (fun M : DickeMatrix => M 0 2) hcomm
  have h03 := congrArg (fun M : DickeMatrix => M 0 3) hcomm
  have h12 := congrArg (fun M : DickeMatrix => M 1 2) hcomm
  have h13 := congrArg (fun M : DickeMatrix => M 1 3) hcomm
  have h23 := congrArg (fun M : DickeMatrix => M 2 3) hcomm
  norm_num [residualEntries, weightedEntries, Matrix.mul_apply, Fin.sum_univ_succ]
    at h01 h02 h03 h12 h13 h23
  have hc : S*c - ((U-3*R)*g + (E-J)*r + R*j) = 0 := by
    linear_combination h23
  have hp : S^2*p -
      (S*((D-J)*g + U*r + G*j) - 3*G*((U-3*R)*g + (E-J)*r + R*j)) = 0 := by
    linear_combination S*h13 - 3*G*hc
  have ha : S^3*a -
      (S^2*(3*P*g + 3*C*r + S*j) -
        3*G*(S*((D-J)*g + U*r + G*j) - 3*G*((U-3*R)*g + (E-J)*r + R*j)) -
        3*R*S*((U-3*R)*g + (E-J)*r + R*j)) = 0 := by
    linear_combination S^2*h03 - 3*G*hp - 3*R*S*hc
  funext i
  fin_cases i <;>
    norm_num [reducedRows, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply]
  · linear_combination (S^3/3)*h01 - P*ha - (D-A)*S*hp - (U-3*P)*S^2*hc
  · linear_combination (S^3/3)*h02 - C*ha - U*S*hp - (E-A)*S^2*hc
  · linear_combination (S^2/3)*h12 - C*hp - (U-P)*S*hc

set_option maxHeartbeats 4000000 in
private theorem reducedRows_det (x z t : ℝ) :
    let b := 1 - z^2
    let m := 1 + z
    let n := 1 - z
    (reducedRows (t*m^3) (x*m^2) (t*x^2*m) (x^3)
      (t*m*(2*x^2+b)) (x*(x^2+2*b)) (t*x^2*n)
      (t*n*(2*x^2+b)) (x*n^2) (t*n^3)).det =
      -64*x^21*z^3*(1-t^2)^2*b*(x^2+3*b)*(x^2+b)*(b-x^2) := by
  norm_num [Matrix.det_fin_three, reducedRows] <;> ring

private theorem residual_zero (x z t : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hb : 0 < 1-z^2) (hδ : 0 < 1-z^2-x^2) (ht : 0 < 1-t^2)
    (V : DickeMatrix) (hg : dickeGram * V = Vᵀ * dickeGram)
    (hφ : singletFromDicke V = 0) (h03 : V 0 3 = 0)
    (hcomm : V * dickeDecision x z t = dickeDecision x z t * V) : V = 0 := by
  let b := 1-z^2
  let m := 1+z
  let n := 1-z
  let B := reducedRows (t*m^3) (x*m^2) (t*x^2*m) (x^3)
    (t*m*(2*x^2+b)) (x*(x^2+2*b)) (t*x^2*n)
    (t*n*(2*x^2+b)) (x*n^2) (t*n^3)
  have hdet : B.det ≠ 0 := by
    have he : B.det = -64*x^21*z^3*(1-t^2)^2*b*(x^2+3*b)*(x^2+b)*(b-x^2) :=
      reducedRows_det x z t
    rw [he]
    have hb' : 0 < b := hb
    have hd' : 0 < b-x^2 := hδ
    have hp : 0 < 64*x^21*z^3*(1-t^2)^2*b*(x^2+3*b)*(x^2+b)*(b-x^2) := by
      positivity
    simpa only [neg_mul] using (neg_neg_of_pos hp).ne
  have hform := residual_form V hg hφ
  rw [h03] at hform
  conv at hcomm =>
    lhs
    rw [hform]
  conv at hcomm =>
    rhs
    rw [hform]
  have hmul : B *ᵥ ![V 1 3, V 2 3, V 3 3] = 0 :=
    residual_elimination _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcomm
  have hv : (![V 1 3, V 2 3, V 3 3] : Fin 3 → ℝ) = 0 := by
    calc
      _ = B⁻¹ *ᵥ (B *ᵥ ![V 1 3, V 2 3, V 3 3]) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hg0 : V 1 3 = 0 := by
    simpa using congrArg (fun v : Fin 3 → ℝ => v 0) hv
  have hr0 : V 2 3 = 0 := by
    simpa using congrArg (fun v : Fin 3 → ℝ => v 1) hv
  have hj0 : V 3 3 = 0 := by
    simpa using congrArg (fun v : Fin 3 → ℝ => v 2) hv
  rw [hg0, hr0, hj0] at hcomm hform
  have hc := congrArg (fun M : DickeMatrix => M 2 3) hcomm
  have hp := congrArg (fun M : DickeMatrix => M 1 3) hcomm
  have ha := congrArg (fun M : DickeMatrix => M 0 3) hcomm
  norm_num [residualEntries, dickeDecision, weightedEntries, Matrix.mul_apply,
    Fin.sum_univ_succ] at hc hp ha
  have hx3 : x^3 ≠ 0 := pow_ne_zero 3 hx.ne'
  have hc0 : V 2 0 = 0 :=
    (mul_eq_zero.mp (show V 2 0 * x^3 = 0 by linear_combination hc)).resolve_right hx3
  rw [hc0] at hp ha
  have hp0 : V 1 0 = 0 :=
    (mul_eq_zero.mp (show V 1 0 * x^3 = 0 by linear_combination hp)).resolve_right hx3
  rw [hp0] at ha
  have ha0 : V 0 0 = 0 :=
    (mul_eq_zero.mp (show V 0 0 * x^3 = 0 by linear_combination ha)).resolve_right hx3
  rw [ha0, hp0, hc0] at hform
  rw [hform]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [residualEntries, weightedEntries]

private def residualScale (x z t : ℝ) : ℝ :=
  let b := 1-z^2
  x^3*(1-t^2)*b*(x^2+3*b)*(x^2+b)

-- This is the solution of the six commutator equations with (0,3) entry
-- residualScale. Pairing the coefficients at z and -z keeps the formula short.
private def residual (x z t : ℝ) : DickeMatrix :=
  let b := 1-z^2
  let y := x^2
  let δ := b-y
  let v := 1-t^2
  let cEven := -δ^3 + 2*v*b*y*(b+3*y)
  let cOdd := v*b*(b+y)*(b+3*y)
  let pEven := v*y*(2-b)*(b+y)*(3*b+y)
  let pOdd := -2*δ^3 - 2*v*(y^3-5*b*y^2-3*b^2*y-b^3)
  let aEven :=
    -δ^3*(y+4*z^2) + 2*v*(b+3*y)*(-2*b^3-4*b^2*y+2*b^2+3*b*y^2+4*b*y-2*y^2)
  let aOdd := v*y*(4-b)*(b+y)*(b+3*y)
  residualEntries (t*(aEven+z*aOdd)) (x*(pEven+z*pOdd)) (t*y*(cEven+z*cOdd))
    (residualScale x z t) (t*y*(cEven-z*cOdd)) (x*(pEven-z*pOdd)) (t*(aEven-z*aOdd))

set_option maxHeartbeats 6000000 in
private theorem residual_comm (x z t : ℝ) :
    residual x z t * dickeDecision x z t = dickeDecision x z t * residual x z t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [residual, residualScale, residualEntries, dickeDecision, weightedEntries,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem residual_adjoint (x z t : ℝ) :
    dickeGram * residual x z t = (residual x z t)ᵀ * dickeGram := by
  unfold residual residualEntries
  apply weightedEntries_adjoint

private theorem residual_singlet (x z t : ℝ) : singletFromDicke (residual x z t) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singletFromDicke, residual, residualEntries, weightedEntries] <;> ring

private def particular (x z t : ℝ) : DickeMatrix :=
  dickeDecision x z t - (t*(1-z^2-x^2)) • (1 : DickeMatrix)

private def particularTrace (x z t : ℝ) : ℝ := 8*t*(x^2+z^2)

private theorem particular_trace (x z t : ℝ) :
    (particular x z t).trace = particularTrace x z t := by
  norm_num [particular, particularTrace, dickeDecision, weightedEntries,
    Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_succ, smul_eq_mul] <;> ring

private theorem particular_singlet (x z t : ℝ) :
    singletFromDicke (particular x z t) = (1-z^2-x^2) • singletDirection x z t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singletFromDicke, singletDirection, particular, dickeDecision,
      weightedEntries, Matrix.one_apply, smul_eq_mul] <;> ring

private theorem singletFromDicke_sub_smul (k l : ℝ) (A B : DickeMatrix) :
    singletFromDicke (k • A - l • B) = k • singletFromDicke A - l • singletFromDicke B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [singletFromDicke, smul_eq_mul] <;> ring

private def squareEntryDifference (N : DickeMatrix) : ℝ :=
  (N * N) 1 2 - 3*(N * N) 0 3

private def traceFreeResidual (x z t : ℝ) : DickeMatrix :=
  particularTrace x z t • residual x z t -
    (residual x z t).trace • particular x z t

private def intervalPolynomial (x z t : ℝ) : ℝ :=
  let b := 1-z^2
  x^2*(x^2+3*b)^2 - t^2*b*(3*x^2+b)^2

set_option maxHeartbeats 12000000 in
-- This is the replayer's square-entry identity after clearing denominators.
private theorem traceFreeResidual_square (x z t : ℝ) :
    squareEntryDifference (traceFreeResidual x z t) =
      -24*t*z^2*(1-z^2-x^2)^2 * intervalPolynomial x z t *
        x^3*(1-t^2)*(x^2+(1-z^2))*(particularTrace x z t)^2 := by
  norm_num [squareEntryDifference, traceFreeResidual, particular, particularTrace,
    residual, residualScale, residualEntries, intervalPolynomial, dickeDecision, weightedEntries,
    Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_succ,
    smul_eq_mul] <;> ring

private theorem intervalPolynomial_pos (x z t : ℝ) (hx : 0 < x)
    (hδ : 0 < 1-z^2-x^2) (hcentral : t^2*(1-z^2) < x^2) :
    0 < intervalPolynomial x z t := by
  let b := 1-z^2
  have hd : x^2 < b := by dsimp [b]; linarith
  have hb : 0 < b := lt_trans (sq_pos_of_pos hx) hd
  have hrs : 0 < 3*x^2+b := by positivity
  have hls : 0 < x^2+3*b := by positivity
  have hdiff : 0 < (x^2+3*b)^2 - (3*x^2+b)^2 := by
    have h₁ : 0 < (x^2+3*b) - (3*x^2+b) := by linarith
    have h₂ : 0 < (x^2+3*b) + (3*x^2+b) := add_pos hls hrs
    calc
      0 < ((x^2+3*b)-(3*x^2+b))*((x^2+3*b)+(3*x^2+b)) := mul_pos h₁ h₂
      _ = _ := by ring
  have h₁ := mul_pos (sq_pos_of_pos hx) hdiff
  have h₂ := mul_pos (sub_pos.mpr (show t^2*b < x^2 from hcentral)) (sq_pos_of_pos hrs)
  change 0 < x^2*(x^2+3*b)^2 - t^2*b*(3*x^2+b)^2
  calc
    0 < x^2*((x^2+3*b)^2 - (3*x^2+b)^2) +
        (x^2-t^2*b)*(3*x^2+b)^2 := add_pos h₁ h₂
    _ = _ := by ring

private theorem squareEntryDifference_smul (k : ℝ) (M : DickeMatrix) :
    squareEntryDifference (k • M) = k^2 * squareEntryDifference M := by
  rw [squareEntryDifference, smul_mul_smul_comm]
  simp only [squareEntryDifference, Matrix.smul_apply, smul_eq_mul]
  ring

/-- At either nonzero central prior there is no real weighted self-adjoint
Dicke block commuting with the decision matrix, having the specified singlet
block and zero trace, and squaring to a scalar matrix. -/
theorem centralPrior_obstruction (x z t λ : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hδ : 0 < 1-z^2-x^2) (ht : t ≠ 0) (hcentral : t^2*(1-z^2) < x^2)
    (N : DickeMatrix) (hg : dickeGram * N = Nᵀ * dickeGram)
    (hcomm : N * dickeDecision x z t = dickeDecision x z t * N)
    (hsinglet : singletFromDicke N = singletDirection x z t)
    (htrace : N.trace = 0) (hsquare : N * N = λ • (1 : DickeMatrix)) : False := by
  let b := 1-z^2
  let δ := 1-z^2-x^2
  let D := dickeDecision x z t
  let A := particular x z t
  let K := residualScale x z t
  let C := residual x z t
  let T := particularTrace x z t
  let W := traceFreeResidual x z t
  let V := δ • N - A
  let s := V 0 3
  have hy : 0 < x^2 := sq_pos_of_pos hx
  have hxb : x^2 < b := by dsimp [b]; linarith
  have hb : 0 < b := lt_trans hy hxb
  have ht' : 0 < 1-t^2 := by
    have hp : t^2*b < 1*b := lt_trans hcentral (by simpa using hxb)
    exact sub_pos.mpr ((mul_lt_mul_right hb).mp hp)
  have hK : 0 < K := by
    change 0 < x^3*(1-t^2)*b*(x^2+3*b)*(x^2+b)
    positivity
  have hT : T ≠ 0 := by
    change 8*t*(x^2+z^2) ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)
  have hDg : dickeGram * D = Dᵀ * dickeGram := by
    unfold D dickeDecision
    apply weightedEntries_adjoint
  have hAg : dickeGram * A = Aᵀ * dickeGram := by
    change dickeGram * (D - (t*δ) • (1 : DickeMatrix)) =
      (D - (t*δ) • (1 : DickeMatrix))ᵀ * dickeGram
    simp only [Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.one_mul, Matrix.mul_one, hDg]
  have hVg : dickeGram * V = Vᵀ * dickeGram := by
    simp only [V, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hg, hAg]
  have hVcomm : V * D = D * V := by
    change (δ • N - (D - (t*δ) • (1 : DickeMatrix))) * D =
      D * (δ • N - (D - (t*δ) • (1 : DickeMatrix)))
    have hND : N * D = D * N := hcomm
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.one_mul, Matrix.mul_one, hND]
  have hVφ : singletFromDicke V = 0 := by
    have he : V = δ • N - (1 : ℝ) • A := by simp [V]
    have hAφ : singletFromDicke A = δ • singletDirection x z t := particular_singlet x z t
    rw [he, singletFromDicke_sub_smul, hsinglet, one_smul, hAφ, sub_self]
  have hC03 : C 0 3 = K := rfl
  have hCV : K • V = s • C := by
    apply sub_eq_zero.mp
    apply residual_zero x z t hx hz hb hδ ht'
    · simp only [Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hVg, show dickeGram * C =
          Cᵀ * dickeGram from residual_adjoint x z t]
    · simp [singletFromDicke_sub_smul, hVφ, show singletFromDicke C = 0 from
        residual_singlet x z t]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hC03, ← show s = V 0 3 from rfl]
      ring
    · simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
        show V * dickeDecision x z t = dickeDecision x z t * V from hVcomm,
        show C * dickeDecision x z t = dickeDecision x z t * C from residual_comm x z t]
  have hVtrace : V.trace = -T := by
    simp only [V, A, T, Matrix.trace_sub, Matrix.trace_smul, htrace, smul_zero,
      particular_trace, zero_sub]
  have htr : K*(-T) = s*C.trace := by
    simpa only [Matrix.trace_smul, hVtrace, smul_eq_mul] using congrArg Matrix.trace hCV
  -- Multiply the residual equation by the particular trace so it applies
  -- even when the residual trace vanishes.
  have hsc : (K*T*δ) • N = s • W := by
    ext i j
    have he := congrArg (fun M : DickeMatrix => M i j) hCV
    simp only [V, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he
    simp only [W, traceFreeResidual, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    change (K*T*δ)*N i j = s*(T*C i j - C.trace*A i j)
    linear_combination T*he - A i j*htr
  have hs : s ≠ 0 := by
    intro he
    rw [he, zero_mul] at htr
    exact (mul_ne_zero hK.ne' (neg_ne_zero.mpr hT)) htr
  have hNzero : squareEntryDifference N = 0 := by
    norm_num [squareEntryDifference, hsquare, Matrix.one_apply, smul_eq_mul]
  have hWzero : squareEntryDifference W = 0 := by
    have he := congrArg squareEntryDifference hsc
    rw [squareEntryDifference_smul, squareEntryDifference_smul, hNzero, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 2 hs)
  have hL : 0 < intervalPolynomial x z t := intervalPolynomial_pos x z t hx hδ hcentral
  have hδ' : 0 < δ := hδ
  have hsum : 0 < x^2 + b := add_pos hy hb
  have hT2 : 0 < T^2 := sq_pos_of_ne_zero hT
  have hpositive :
      0 < z^2*δ^2*intervalPolynomial x z t*x^3*(1-t^2)*(x^2+b)*T^2 := by positivity
  have hprod :
      -24*t*z^2*δ^2 * intervalPolynomial x z t * x^3*(1-t^2)*(x^2+b)*T^2 ≠ 0 := by
    have ht24 : -24*t ≠ 0 := mul_ne_zero (by norm_num) ht
    simpa only [mul_assoc] using mul_ne_zero ht24 hpositive.ne'
  exact hprod ((traceFreeResidual_square x z t).symm.trans hWzero)

set_option maxHeartbeats 3500000 in
/-- At equal priors, the physical square is `x^2 I`. The commutator forces
the even part to vanish, and the odd block then has no such square. -/
theorem equalPrior_obstruction (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hδ : 0 < 1-z^2-x^2) (N : DickeMatrix)
    (hg : dickeGram * N = Nᵀ * dickeGram)
    (hcomm : N * dickeDecision x z 0 = dickeDecision x z 0 * N)
    (hsinglet : singletFromDicke N = singletDirection x z 0)
    (hsquare : N * N = x^2 • (1 : DickeMatrix)) : False := by
  let b := 1-z^2
  have hb : 0 < b := by dsimp [b]; nlinarith [sq_nonneg x]
  let E : DickeMatrix := fun i j => if (i.val+j.val)%2 = 0 then N i j else 0
  have heG : dickeGram * E = Eᵀ * dickeGram := by
    ext i j
    have h := congrArg (fun M : DickeMatrix => M i j) hg
    fin_cases i <;> fin_cases j <;>
      norm_num [E, dickeGram, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.transpose_apply] at h ⊢ <;> exact h
  have heComm : E * dickeDecision x z 0 = dickeDecision x z 0 * E := by
    ext i j
    have h := congrArg (fun M : DickeMatrix => M i j) hcomm
    fin_cases i <;> fin_cases j <;>
      norm_num [E, dickeDecision, weightedEntries, Matrix.mul_apply, Fin.sum_univ_succ]
        at h ⊢ <;> exact h
  have heSinglet : singletFromDicke E = 0 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) hsinglet
    fin_cases i <;> fin_cases j <;>
      norm_num [E, singletFromDicke, singletDirection] at h ⊢ <;> exact h
  have hezero : E = 0 := residual_zero x z 0 hx hz hb hδ (by norm_num) E
    heG heSinglet (by norm_num [E]) heComm
  have hEven (i j : Fin 4) (h : (i.val+j.val)%2 = 0) : N i j = 0 := by
    simpa [E, h] using congrArg (fun M : DickeMatrix => M i j) hezero
  let p := N 1 0
  let q := N 1 2
  let r := N 2 3
  let s := N 0 3
  have hform : N = weightedEntries 0 p 0 s 0 q 0 0 r 0 := by
    ext i j
    have h := congrArg (fun M : DickeMatrix => M i j) hg
    fin_cases i <;> fin_cases j <;>
      norm_num [p, q, r, s, dickeGram, weightedEntries, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Matrix.transpose_apply] at h ⊢ <;>
      first | exact hEven _ _ (by decide) | linarith only [h]
  have hφ := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hsinglet
  have hq : q = 3*s+2*x := by
    rw [hform] at hφ
    norm_num [weightedEntries, singletFromDicke, singletDirection] at hφ
    linarith only [hφ]
  have hs00 := congrArg (fun M : DickeMatrix => M 0 0) hsquare
  have hs11 := congrArg (fun M : DickeMatrix => M 1 1) hsquare
  have hs33 := congrArg (fun M : DickeMatrix => M 3 3) hsquare
  have hs02 := congrArg (fun M : DickeMatrix => M 0 2) hsquare
  have hc02 := congrArg (fun M : DickeMatrix => M 0 2) hcomm
  rw [hform] at hs00 hs11 hs33 hs02 hc02
  norm_num [dickeDecision, weightedEntries, Matrix.mul_apply, Matrix.one_apply,
    Fin.sum_univ_succ, smul_eq_mul] at hs00 hs11 hs33 hs02 hc02
  have hsq : (q-s)*(q+s) = 0 := by linear_combination hs11 - hs00
  rcases mul_eq_zero.mp hsq with hsame | hopp
  · have hs : s = -x := by linarith only [hq, hsame]
    have hq' : q = -x := by linarith only [hq, hs]
    have hp : p = 0 := by
      rw [hs] at hs00
      by_contra hp
      nlinarith only [hs00, sq_pos_of_ne_zero hp]
    have hr : r = 0 := by
      rw [hs] at hs33
      by_contra hr
      nlinarith only [hs33, sq_pos_of_ne_zero hr]
    rw [hp, hr, hs, hq'] at hc02
    have hbad : 12*x^2*z = 0 := by linear_combination hc02
    exact (show 0 < 12*x^2*z by positivity).ne' hbad
  · have hs : s = -x/2 := by linarith only [hq, hopp]
    have hq' : q = x/2 := by linarith only [hq, hs]
    have hr : r = p := by
      rw [hs, hq'] at hs02
      have he : x*(r-p) = 0 := by linear_combination (-2/3 : ℝ)*hs02
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx.ne')
    have hp : p^2 = x^2/4 := by
      rw [hs] at hs00
      nlinarith only [hs00]
    have hpx : p ≤ x/2 := by
      by_contra! hlt
      have hpos := mul_pos (sub_pos.mpr hlt) (show 0 < p+x/2 by linarith)
      nlinarith only [hpos, hp]
    rw [hr, hs, hq'] at hc02
    have he : x*(2*b*p - x*(1+z^2)) = 0 := by
      dsimp [b]
      linear_combination (1/3 : ℝ)*hc02
    have he' : 2*b*p - x*(1+z^2) = 0 := (mul_eq_zero.mp he).resolve_left hx.ne'
    have hle := mul_le_mul_of_nonneg_left hpx (show 0 ≤ 2*b by positivity)
    have hpos := mul_pos hx (sq_pos_of_pos hz)
    dsimp [b] at he' hle
    nlinarith only [he', hle, hpos]

#print axioms dickeFrame_gram
#print axioms decision_complex
#print axioms decision_blocks
#print axioms singletFromDicke_eq_compression
#print axioms centralPrior_obstruction
#print axioms equalPrior_obstruction

end D5.S3.Quantum.Measurement.WuGibbsCentralPriorObstruction
