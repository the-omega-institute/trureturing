import D5.S3.Quantum.Measurement.WuGibbsThreeCopyDiscrimination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import OmegaBuild.Commands

/-! The polar-frame obstruction shared by the two bipartitions of the
four-copy active Wu Gibbs discrimination problem. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace D5.S3.Quantum.Measurement.WuGibbsFourCopyPPT

open _root_.Matrix
open scoped _root_.Matrix MatrixOrder ComplexOrder

/-- The unnormalized oriented normal to the spin-two polar frame. -/
def polarNormal (a d : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt 6 * d ^ 2, -2 * a * d, Real.sqrt 6 * a ^ 2]

/-- The length of the spin-two normal. -/
def normalLength (a d : ℝ) : ℝ := Real.sqrt (6 * a ^ 4 + 4 * a ^ 2 * d ^ 2 + 6 * d ^ 4)

/-- The length of the nonzero row in the spin-one chiral block. -/
def spinOneLength (a d : ℝ) : ℝ := Real.sqrt (a ^ 2 + d ^ 2)

private def constraintMatrix (a d L t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -6 * a ^ 2 - L, -2 * t * a * d;
     -t * a ^ 2, 0, t * (L + d ^ 2);
     t * d ^ 2, -2 * a * d, t * a ^ 2]

private def constraintRhs (a d k : ℝ) : Fin 3 → ℝ := ![-k * a, -k * d, 0]

private theorem constraintDet (a d L t : ℝ) (ht : t ^ 2 = 6)
    (hL : L ^ 2 = 4 * (a ^ 2 + d ^ 2) ^ 2 + 2 * (a ^ 2 - d ^ 2) ^ 2) :
    (constraintMatrix a d L t).det =
      -3 * L * (4 * (a ^ 2 + d ^ 2) - L) * (2 * (a ^ 2 + d ^ 2) + L) := by
  rw [Matrix.det_fin_three]
  simp [constraintMatrix]
  ring_nf
  simp only [ht]
  linear_combination (6 * a ^ 2 - 3 * L) * hL

-- These are the three Cramer determinants for the right hand side divided by L.
private theorem cramerEntries (a d L t k : ℝ) (ht : t ^ 2 = 6) :
    Matrix.cramer (constraintMatrix a d L t) (constraintRhs a d k) =
      ![-3 * t * k * a ^ 2 * d * (L + 2 * (a ^ 2 + d ^ 2)),
        -6 * k * a * (L * d ^ 2 + a ^ 4 + 3 * d ^ 4),
        -t * k * d * (-L * d ^ 2 + 2 * a ^ 4 - 6 * a ^ 2 * d ^ 2)] := by
  ext i
  fin_cases i <;>
    rw [Matrix.cramer_apply, Matrix.det_fin_three] <;>
    norm_num [Matrix.updateCol_apply, constraintMatrix, constraintRhs] <;>
    ring_nf <;> simp only [ht] <;> ring

private theorem constraintNormDeficit (a d L t k : ℝ) (ht : t ^ 2 = 6) (hk : k ^ 2 = 3)
    (hL : L ^ 2 = 4 * (a ^ 2 + d ^ 2) ^ 2 + 2 * (a ^ 2 - d ^ 2) ^ 2) :
    let M := constraintMatrix a d L t
    let c := L • constraintRhs a d k
    (a ^ 2 + d ^ 2) * M.det ^ 2 - (M.adjugate *ᵥ c) ⬝ᵥ (M.adjugate *ᵥ c) =
      72 * (a ^ 2 - d ^ 2) ^ 4 * L ^ 2 * (2 * (a ^ 2 + d ^ 2) + L) := by
  dsimp only
  rw [← Matrix.cramer_eq_adjugate_mulVec, map_smul, cramerEntries _ _ _ _ _ ht,
    constraintDet _ _ _ _ ht hL, Matrix.vec3_dotProduct]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring_nf
  simp only [ht, hk]
  linear_combination
    (L ^ 2 * (9 * (a ^ 2 + d ^ 2) * L ^ 2 - 36 * (a ^ 2 + d ^ 2) ^ 2 * L -
      18 * (3 * a ^ 2 + d ^ 2) * (a ^ 4 + 7 * a ^ 2 * d ^ 2 + 4 * d ^ 4))) * hL

/-- In the interior (a>d>0), the two partial-transpose entry equations shared
by the four-copy compressed blocks contradict the positively oriented polar frame. -/
theorem polarFrame_obstruction (a d : ℝ) (hd : 0 < d) (ha : d < a)
    (U : Matrix (Fin 3) (Fin 2) ℝ) (hIsometry : Uᵀ * U = 1)
    (hOrientation : (fun i => U i 1) =
      ((normalLength a d)⁻¹ • polarNormal a d) ⨯₃ (fun i => U i 0)) :
    ¬ (Real.sqrt 6 * U 0 1 - U 1 0 = -(Real.sqrt 3 * a / spinOneLength a d) ∧
       Real.sqrt 6 * U 2 0 - U 1 1 = -(Real.sqrt 3 * d / spinOneLength a d)) := by
  intro ⟨hFirstEntry, hSecondEntry⟩
  let L := normalLength a d
  let h := spinOneLength a d
  let p := polarNormal a d
  let w : Fin 3 → ℝ := fun i => U i 0
  let v : Fin 3 → ℝ := fun i => U i 1
  let t := Real.sqrt (6 : ℝ)
  let k := Real.sqrt (3 : ℝ)
  have ht : t ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have haPos : 0 < a := hd.trans ha
  have hLPos : 0 < L := Real.sqrt_pos.2 (by change 0 < 6*a^4+4*a^2*d^2+6*d^4; positivity)
  have hhPos : 0 < h := Real.sqrt_pos.2 (by change 0 < a^2+d^2; positivity)
  have hhSq : h ^ 2 = a ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hLSq : L ^ 2 = 6 * a ^ 4 + 4 * a ^ 2 * d ^ 2 + 6 * d ^ 4 :=
    Real.sq_sqrt (by positivity)
  have hLength : L ^ 2 = 4 * (a ^ 2 + d ^ 2) ^ 2 + 2 * (a ^ 2 - d ^ 2) ^ 2 := by
    rw [hLSq]
    ring
  have hpNorm : p ⬝ᵥ p = L ^ 2 := by
    rw [hLSq, Matrix.vec3_dotProduct]
    change t * d ^ 2 * (t * d ^ 2) + (-2 * a * d) * (-2 * a * d) +
      t * a ^ 2 * (t * a ^ 2) = _
    ring_nf
    simp only [ht]
    ring
  have hCol (j : Fin 2) : (fun i => U i j) ⬝ᵥ (fun i => U i j) = 1 := by
    have hj := congrFun (congrFun hIsometry j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct] using hj
  have hw : w ⬝ᵥ w = 1 := hCol 0
  have hv : v ⬝ᵥ v = 1 := hCol 1
  change v = (L⁻¹ • p) ⨯₃ w at hOrientation
  have hCross : L • v = p ⨯₃ w := by
    rw [hOrientation, map_smul, LinearMap.smul_apply, smul_smul,
      mul_inv_cancel₀ hLPos.ne', one_smul]
  have hPerp : p ⬝ᵥ w = 0 := by
    have hx := cross_dot_cross p w p w
    rw [← hCross, smul_dotProduct, dotProduct_smul, hv, hpNorm, hw, dotProduct_comm w p] at hx
    simp only [smul_eq_mul, mul_one] at hx
    exact mul_self_eq_zero.mp (by nlinarith only [hx])
  have hCross0 : L * v 0 = -2 * a * d * w 2 - t * a ^ 2 * w 1 :=
    congrFun (hCross.trans (cross_apply p w)) 0
  have hCross1 : L * v 1 = t * a ^ 2 * w 0 - t * d ^ 2 * w 2 :=
    congrFun (hCross.trans (cross_apply p w)) 1
  change t * v 0 - w 1 = -(k * a / h) at hFirstEntry
  change t * w 2 - v 1 = -(k * d / h) at hSecondEntry
  let M := constraintMatrix a d L t
  let c := L • constraintRhs a d k
  have hSystem : M *ᵥ w = h⁻¹ • c := by
    ext i
    fin_cases i <;>
      norm_num [M, c, constraintMatrix, constraintRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · rw [div_eq_mul_inv] at hFirstEntry
      linear_combination L * hFirstEntry - t * hCross0 + (a ^ 2 * w 1) * ht
    · rw [div_eq_mul_inv] at hSecondEntry
      linear_combination L * hSecondEntry + hCross1
    · simpa [p, polarNormal, t, dotProduct, Fin.sum_univ_succ, add_assoc] using hPerp
  let y := M.adjugate *ᵥ c
  have hCramer : y = (h * M.det) • w := by
    have he := congrArg (fun u => M.adjugate *ᵥ u) hSystem
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul] at he
    have he' := congrArg (fun u : Fin 3 → ℝ => h • u) he
    simpa only [smul_smul, mul_inv_cancel₀ hhPos.ne', one_smul, y] using he'.symm
  have hNorm : y ⬝ᵥ y = (a ^ 2 + d ^ 2) * M.det ^ 2 := by
    rw [hCramer, smul_dotProduct, dotProduct_smul, hw]
    simp only [smul_eq_mul, mul_one]
    rw [← hhSq]
    ring
  have hDeficit := constraintNormDeficit a d L t k ht hk hLength
  change (a ^ 2 + d ^ 2) * M.det ^ 2 - y ⬝ᵥ y =
    72 * (a ^ 2 - d ^ 2) ^ 4 * L ^ 2 * (2 * (a ^ 2 + d ^ 2) + L) at hDeficit
  rw [hNorm, sub_self] at hDeficit
  have hdiff : 0 < a ^ 2 - d ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ha) (add_pos haPos hd)]
  have hPositive : 0 < 72 * (a ^ 2 - d ^ 2) ^ 4 * L ^ 2 * (2 * (a ^ 2 + d ^ 2) + L) := by
    positivity
  exact hPositive.ne hDeficit

/-- The common spin-two even-to-odd block, in symmetric Dicke coordinates. -/
def spinTwoBlock (a d b : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  (2 * b) • !![2 * a ^ 3, 2 * a * b ^ 2;
    Real.sqrt 6 * a * (a * d + b ^ 2), Real.sqrt 6 * d * (a * d + b ^ 2);
    2 * d * b ^ 2, 2 * d ^ 3]

private theorem spinTwoBlock_cross (a d b : ℝ) :
    (fun i => spinTwoBlock a d b i 0) ⨯₃ (fun i => spinTwoBlock a d b i 1) =
      ((2 * b) ^ 2 * (2 * (a * d - b ^ 2) * (a * d + b ^ 2))) • polarNormal a d := by
  rw [cross_apply]
  ext i
  fin_cases i <;>
    norm_num [spinTwoBlock, polarNormal, Matrix.smul_apply, smul_eq_mul] <;> ring

private theorem polar_orientation (a d b : ℝ) (hd : 0 < d) (ha : d < a) (hb : 0 < b)
    (hMixed : b ^ 2 < a * d) (U : Matrix (Fin 3) (Fin 2) ℝ) (hIsometry : Uᵀ * U = 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : 0 < H.det) (hPolar : spinTwoBlock a d b = U * H) :
    (fun i => U i 1) = ((normalLength a d)⁻¹ • polarNormal a d) ⨯₃ (fun i => U i 0) := by
  let w : Fin 3 → ℝ := fun i => U i 0
  let v : Fin 3 → ℝ := fun i => U i 1
  let p := polarNormal a d
  let L := normalLength a d
  let k := (2 * b) ^ 2 * (2 * (a * d - b ^ 2) * (a * d + b ^ 2))
  have haPos : 0 < a := hd.trans ha
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hL : 0 < L := Real.sqrt_pos.2 (by change 0 < 6*a^4+4*a^2*d^2+6*d^4; positivity)
  have hGram (i j : Fin 2) : (fun k => U k i) ⬝ᵥ (fun k => U k j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    congrFun (congrFun hIsometry i) j
  have hw : w ⬝ᵥ w = 1 := (hGram 0 0).trans (Matrix.one_apply_eq 0)
  have hv : v ⬝ᵥ v = 1 := (hGram 1 1).trans (Matrix.one_apply_eq 1)
  have hwv : w ⬝ᵥ v = 0 := (hGram 0 1).trans (by norm_num [Matrix.one_apply])
  have hp : p ⬝ᵥ p = L ^ 2 := by
    unfold p L normalLength polarNormal
    rw [Real.sq_sqrt (by positivity), Matrix.vec3_dotProduct]
    have ht : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring_nf
    simp only [ht]
    ring
  have hCross : H.det • (w ⨯₃ v) = k • p := by
    have hSource := spinTwoBlock_cross a d b
    rw [hPolar] at hSource
    refine Eq.trans ?_ hSource
    rw [cross_apply, Matrix.det_fin_two]
    ext i
    fin_cases i <;>
      norm_num [cross_apply, w, v, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;> ring
  have hCrossNorm := cross_dot_cross w v w v
  rw [hw, hv, hwv, dotProduct_comm v w, hwv] at hCrossNorm
  norm_num at hCrossNorm
  have hLengths := congrArg (fun u : Fin 3 → ℝ => u ⬝ᵥ u) hCross
  simp only [smul_dotProduct, dotProduct_smul, hCrossNorm, hp, smul_eq_mul, mul_one] at hLengths
  have hDet : H.det = k * L := by
    have hsum : 0 < H.det + k * L := add_pos hH (mul_pos hk hL)
    have hfactor : (H.det - k * L) * (H.det + k * L) = 0 := by
      linear_combination hLengths
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hsum.ne')
  have hNormalized : w ⨯₃ v = L⁻¹ • p := by
    funext i
    have hi := congrFun hCross i
    change H.det * (w ⨯₃ v) i = k * p i at hi
    change (w ⨯₃ v) i = L⁻¹ * p i
    rw [hDet, mul_assoc] at hi
    apply (eq_inv_mul_iff_mul_eq₀ hL.ne').mpr
    have he := mul_left_cancel₀ hk.ne' hi
    simpa [mul_comm] using he
  change v = (L⁻¹ • p) ⨯₃ w
  rw [← hNormalized, cross_cross_eq_smul_sub_smul, hw, dotProduct_comm v w, hwv,
    one_smul, zero_smul, sub_zero]

private def oneThreeEven (r : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 3) ℝ :=
  (!![1,0,0; 0,0,0; 0,r/2,0; 0,0,0; 0,0,0; 0,r/2,0; 0,0,0; 0,0,1]).submatrix
    finProdFinEquiv id

private def oneThreeOdd (s : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2) ℝ :=
  (!![0,0; s/2,0; 0,0; 0,1/2; 1/2,0; 0,0; 0,s/2; 0,0]).submatrix
    finProdFinEquiv id

private def oneThreeAlt (r s : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 3) ℝ :=
  (!![0,0,0; 1/2,0,0; 0,r/2,0; 0,0,s/2; -s/2,0,0; 0,-r/2,0; 0,0,-1/2; 0,0,0]).submatrix
    finProdFinEquiv id

private def twoTwoEven (r s : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3) ℝ :=
  (!![1,0,0; 0,0,0; 0,r*s/6,0; 0,0,0; 0,r*s/3,0; 0,0,0; 0,r*s/6,0; 0,0,0; 0,0,1]).submatrix
    finProdFinEquiv id

private def twoTwoOdd (r : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 2) ℝ :=
  (!![0,0; r/2,0; 0,0; r/2,0; 0,0; 0,r/2; 0,0; 0,r/2; 0,0]).submatrix
    finProdFinEquiv id

private def twoTwoAlt (r : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3) ℝ :=
  (!![0,0,0; r/2,0,0; 0,r/2,0; -r/2,0,0; 0,0,0; 0,0,r/2; 0,-r/2,0; 0,0,-r/2; 0,0,0]).submatrix
    finProdFinEquiv id

private def spinOneSign (f g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,f,0; f,0,g; 0,g,0]

private def coupledSign {ι : Type} (E : Matrix ι (Fin 3) ℝ) (O : Matrix ι (Fin 2) ℝ)
    (A : Matrix ι (Fin 3) ℝ) (f g : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix ι ι ℝ :=
  E * U * Oᵀ + (E * U * Oᵀ)ᵀ + A * spinOneSign f g * Aᵀ

private def oneThreeCandidate (r s a d f g α : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  let p := oneThreeEven r *ᵥ ![r * s * d ^ 2, -2 * a * d, r * s * a ^ 2]
  let q := oneThreeAlt r s *ᵥ ![d, 0, -a]
  coupledSign (oneThreeEven r) (oneThreeOdd s) (oneThreeAlt r s) f g U +
    Matrix.of (fun i j => α * (p i * q j + q i * p j))

/-- Candidate sign on the compressed (1|3) block, including its even–odd kernel term. -/
def oneThreeSign (a d α : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  oneThreeCandidate (Real.sqrt 2) (Real.sqrt 3) a d
    (a / spinOneLength a d) (d / spinOneLength a d) α U

private def twoTwoCandidate (r s f g : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  coupledSign (twoTwoEven r s) (twoTwoOdd r) (twoTwoAlt r) f g U

/-- Support sign on the compressed (2|2) block in the pair Dicke product basis. -/
def twoTwoSign (a d : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  twoTwoCandidate (Real.sqrt 2) (Real.sqrt 3) (a / spinOneLength a d) (d / spinOneLength a d) U

/-- Transpose the first subsystem in the compressed real product basis. -/
def firstTranspose {ι κ : Type} (A : Matrix (ι × κ) (ι × κ) ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  Matrix.of fun i j => A (j.1, i.2) (i.1, j.2)

private theorem sqrtTwo_mul_sqrtThree : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem oneThree_entry_equations (r s a d f g α : ℝ) (hr : r ^ 2 = 2)
    (U : Matrix (Fin 3) (Fin 2) ℝ)
    (hFixed : firstTranspose (oneThreeCandidate r s a d f g α U) =
      oneThreeCandidate r s a d f g α U) :
    r * s * U 0 1 - U 1 0 = -s * f ∧ r * s * U 2 0 - U 1 1 = -s * g := by
  have h₁ := congrArg (fun A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ => A (0,0) (1,2)) hFixed
  have h₂ := congrArg (fun A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ => A (0,1) (1,3)) hFixed
  norm_num [firstTranspose, oneThreeCandidate, coupledSign, oneThreeEven, oneThreeOdd,
    oneThreeAlt, spinOneSign, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, finProdFinEquiv] at h₁ h₂
  constructor
  · linear_combination -2 * r * h₁ + (U 1 0 - s * f) / 2 * hr
  · linear_combination -2 * r * h₂ + (U 1 1 - s * g) / 2 * hr

private theorem twoTwo_entry_equations (r s f g : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3)
    (U : Matrix (Fin 3) (Fin 2) ℝ)
    (hFixed : firstTranspose (twoTwoCandidate r s f g U) = twoTwoCandidate r s f g U) :
    r * s * U 0 1 - U 1 0 = -s * f ∧ r * s * U 2 0 - U 1 1 = -s * g := by
  have h₁ := congrArg (fun A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ => A (0,0) (1,2)) hFixed
  have h₂ := congrArg (fun A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ => A (0,1) (2,2)) hFixed
  norm_num [firstTranspose, twoTwoCandidate, coupledSign, twoTwoEven, twoTwoOdd, twoTwoAlt,
    spinOneSign, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Fin.sum_univ_succ, finProdFinEquiv] at h₁ h₂
  constructor
  · linear_combination -2 * s * h₁ + (s ^ 2 * U 1 0 / 6 - s * f / 2) * hr + U 1 0 / 3 * hs
  · linear_combination -2 * s * h₂ + (s ^ 2 * U 1 1 / 6 - s * g / 2) * hr + U 1 1 / 3 * hs

/-- Partial transpose moves the (1|3) sign for every allowed kernel coefficient. -/
theorem oneThreeSign_not_fixed (a d b α : ℝ) (hd : 0 < d) (ha : d < a) (hb : 0 < b)
    (hMixed : b ^ 2 < a * d) (U : Matrix (Fin 3) (Fin 2) ℝ) (hIsometry : Uᵀ * U = 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hPositivePolar : 0 < H.det)
    (hPolar : spinTwoBlock a d b = U * H) :
    firstTranspose (oneThreeSign a d α U) ≠ oneThreeSign a d α U := by
  intro h
  have he := oneThree_entry_equations _ _ _ _ _ _ _ (Real.sq_sqrt (by norm_num)) U h
  rw [sqrtTwo_mul_sqrtThree] at he
  exact polarFrame_obstruction a d hd ha U hIsometry
    (polar_orientation a d b hd ha hb hMixed U hIsometry H hPositivePolar hPolar)
    (by simpa [mul_div_assoc, neg_div] using he)

/-- Partial transpose moves the support sign on the (2|2) block. -/
theorem twoTwoSign_not_fixed (a d b : ℝ) (hd : 0 < d) (ha : d < a) (hb : 0 < b)
    (hMixed : b ^ 2 < a * d) (U : Matrix (Fin 3) (Fin 2) ℝ) (hIsometry : Uᵀ * U = 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hPositivePolar : 0 < H.det)
    (hPolar : spinTwoBlock a d b = U * H) :
    firstTranspose (twoTwoSign a d U) ≠ twoTwoSign a d U := by
  intro h
  have he := twoTwo_entry_equations _ _ _ _ (Real.sq_sqrt (by norm_num))
    (Real.sq_sqrt (by norm_num)) U h
  rw [sqrtTwo_mul_sqrtThree] at he
  exact polarFrame_obstruction a d hd ha U hIsometry
    (polar_orientation a d b hd ha hb hMixed U hIsometry H hPositivePolar hPolar)
    (by simpa [mul_div_assoc, neg_div] using he)

open scoped Kronecker

private def activeQubit (a d b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,b; b,d]

private def symmetricPair (r a d b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a^2, r*a*b, b^2; r*a*b, a*d+b^2, r*b*d; b^2, r*b*d, d^2]

private def symmetricTriple (s a d b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a^3, s*a^2*b, s*a*b^2, b^3;
    s*a^2*b, a*(a*d+2*b^2), b*(2*a*d+b^2), s*b^2*d;
    s*a*b^2, b*(2*a*d+b^2), d*(a*d+2*b^2), s*b*d^2;
    b^3, s*b^2*d, s*b*d^2, d^3]

private def pairDicke (r : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ :=
  (!![1,0,0; 0,r/2,0; 0,r/2,0; 0,0,1]).submatrix finProdFinEquiv id

private theorem pairDicke_action (r a d b : ℝ) (hr : r ^ 2 = 2) :
    (activeQubit a d b ⊗ₖ activeQubit a d b) * pairDicke r =
      pairDicke r * symmetricPair r a d b := by
  ext ⟨i, j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [activeQubit, pairDicke, symmetricPair, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv] <;>
    ring_nf <;> simp only [hr] <;> ring

/-- Difference of the two four-copy hypotheses on the two local symmetric pair spaces. -/
def twoTwoDifference (a d b : ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  symmetricPair (Real.sqrt 2) a d b ⊗ₖ symmetricPair (Real.sqrt 2) a d b -
    symmetricPair (Real.sqrt 2) a d (-b) ⊗ₖ symmetricPair (Real.sqrt 2) a d (-b)

/-- Difference of the two four-copy hypotheses on a qubit and the symmetric triple space. -/
def oneThreeDifference (a d b : ℝ) : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  activeQubit a d b ⊗ₖ symmetricTriple (Real.sqrt 3) a d b -
    activeQubit a d (-b) ⊗ₖ symmetricTriple (Real.sqrt 3) a d (-b)

private theorem pairDicke_columns (r : ℝ) (hr : r ^ 2 = 2) :
    (pairDicke r)ᵀ * pairDicke r = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairDicke, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv] <;>
    ring_nf <;> norm_num [hr]

/-- The real isometry from the two pair Dicke spaces to the active four qubits. -/
def twoTwoDickeEmbedding : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (Fin 3 × Fin 3) ℝ :=
  pairDicke (Real.sqrt 2) ⊗ₖ pairDicke (Real.sqrt 2)

/-- The full active difference, grouping the qubits by the balanced bipartition. -/
def twoTwoFullDifference (a d b : ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ :=
  let P := activeQubit a d b ⊗ₖ activeQubit a d b
  let N := activeQubit a d (-b) ⊗ₖ activeQubit a d (-b)
  P ⊗ₖ P - N ⊗ₖ N

/-- The symmetric-pair block reduces the four-copy difference across the balanced cut. -/
theorem twoTwoDifference_intertwines (a d b : ℝ) :
    twoTwoFullDifference a d b * twoTwoDickeEmbedding =
      twoTwoDickeEmbedding * twoTwoDifference a d b := by
  have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [twoTwoFullDifference, twoTwoDickeEmbedding, twoTwoDifference, Matrix.sub_mul,
    Matrix.mul_sub, ← Matrix.mul_kronecker_mul, pairDicke_action _ _ _ _ hr]

private theorem twoTwoDickeEmbedding_columns :
    twoTwoDickeEmbeddingᵀ * twoTwoDickeEmbedding = 1 := by
  have h := pairDicke_columns (Real.sqrt 2) (Real.sq_sqrt (by norm_num))
  simp only [twoTwoDickeEmbedding, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, h, Matrix.one_kronecker_one]

/-- Local Dicke compression of the full balanced difference. -/
theorem twoTwoDifference_compression (a d b : ℝ) :
    twoTwoDickeEmbeddingᵀ * twoTwoFullDifference a d b * twoTwoDickeEmbedding =
      twoTwoDifference a d b := by
  rw [Matrix.mul_assoc, twoTwoDifference_intertwines, ← Matrix.mul_assoc,
    twoTwoDickeEmbedding_columns, Matrix.one_mul]

private abbrev Triple := Fin 2 × (Fin 2 × Fin 2)

private def tripleDicke (s : ℝ) : Matrix Triple (Fin 4) ℝ :=
  (!![1,0,0,0; 0,s/3,0,0; 0,s/3,0,0; 0,0,s/3,0;
    0,s/3,0,0; 0,0,s/3,0; 0,0,s/3,0; 0,0,0,1]).submatrix
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv) id

private theorem tripleDicke_columns (s : ℝ) (hs : s ^ 2 = 3) :
    (tripleDicke s)ᵀ * tripleDicke s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tripleDicke, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv] <;>
    ring_nf <;> norm_num [hs]

set_option maxHeartbeats 1400000 in
-- Compute the four normalized weight columns against the three tensor factors.
private theorem tripleDicke_action (s a d b : ℝ) (hs : s ^ 2 = 3) :
    (activeQubit a d b ⊗ₖ (activeQubit a d b ⊗ₖ activeQubit a d b)) * tripleDicke s =
      tripleDicke s * symmetricTriple s a d b := by
  ext ⟨i, j, k⟩ l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [activeQubit, tripleDicke, symmetricTriple, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv] <;>
    ring_nf <;> norm_num [hs] <;> ring

/-- The real local isometry from the qubit–symmetric-triple space to the active qubits. -/
def oneThreeDickeEmbedding : Matrix (Fin 2 × Triple) (Fin 2 × Fin 4) ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ tripleDicke (Real.sqrt 3)

/-- The full active difference with the first qubit singled out. -/
def oneThreeFullDifference (a d b : ℝ) : Matrix (Fin 2 × Triple) (Fin 2 × Triple) ℝ :=
  let P := activeQubit a d b
  let N := activeQubit a d (-b)
  P ⊗ₖ (P ⊗ₖ (P ⊗ₖ P)) - N ⊗ₖ (N ⊗ₖ (N ⊗ₖ N))

private theorem oneThreeDifference_intertwines (a d b : ℝ) :
    oneThreeFullDifference a d b * oneThreeDickeEmbedding =
      oneThreeDickeEmbedding * oneThreeDifference a d b := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [oneThreeFullDifference, oneThreeDickeEmbedding, oneThreeDifference, Matrix.sub_mul,
    Matrix.mul_sub, ← Matrix.mul_kronecker_mul, tripleDicke_action _ _ _ _ hs,
    Matrix.one_mul, Matrix.mul_one]

private theorem oneThreeDickeEmbedding_columns :
    oneThreeDickeEmbeddingᵀ * oneThreeDickeEmbedding = 1 := by
  have h := tripleDicke_columns (Real.sqrt 3) (Real.sq_sqrt (by norm_num))
  simp only [oneThreeDickeEmbedding, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_one, Matrix.one_mul, h, Matrix.one_kronecker_one]

/-- The local Dicke compression of the full (1|3) difference. -/
theorem oneThreeDifference_compression (a d b : ℝ) :
    oneThreeDickeEmbeddingᵀ * oneThreeFullDifference a d b * oneThreeDickeEmbedding =
      oneThreeDifference a d b := by
  rw [Matrix.mul_assoc, oneThreeDifference_intertwines, ← Matrix.mul_assoc,
    oneThreeDickeEmbedding_columns, Matrix.one_mul]

private theorem activeQubit_Wu (x z : ℝ) :
    (activeQubit ((1 + z) / 2) ((1 - z) / 2) (x / 2)).map Complex.ofReal =
      WuGibbsThreeCopyDiscrimination.qubit x z := rfl

/-- In normalized coordinates the full difference is the active Wu qubit
tensored with the existing three-copy hypotheses, with the same sign choice. -/
theorem oneThreeFullDifference_Wu (x z : ℝ) :
    (oneThreeFullDifference ((1 + z) / 2) ((1 - z) / 2) (x / 2)).map Complex.ofReal =
      WuGibbsThreeCopyDiscrimination.qubit x z ⊗ₖ WuGibbsThreeCopyDiscrimination.threeCopy x z -
      WuGibbsThreeCopyDiscrimination.qubit (-x) z ⊗ₖ WuGibbsThreeCopyDiscrimination.threeCopy (-x) z := by
  ext i j
  simp only [oneThreeFullDifference, WuGibbsThreeCopyDiscrimination.threeCopy,
    Matrix.map_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Complex.ofReal_sub,
    Complex.ofReal_mul, ← activeQubit_Wu, Matrix.map_apply, neg_div]

private def spinTwoTable (t a d b : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  (2*b) • !![2*a^3, 2*a*b^2;
    t*a*(a*d+b^2), t*d*(a*d+b^2);
    2*d*b^2, 2*d^3]

set_option maxHeartbeats 1200000 in
-- Check the tensor difference on the two odd Dicke columns entrywise.
private theorem twoTwoDicke_action (r s a d b : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    (symmetricPair r a d b ⊗ₖ symmetricPair r a d b -
        symmetricPair r a d (-b) ⊗ₖ symmetricPair r a d (-b)) * twoTwoOdd r =
      twoTwoEven r s * spinTwoTable (r*s) a d b := by
  ext ⟨i, j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [symmetricPair, twoTwoOdd, twoTwoEven, spinTwoTable, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv, smul_eq_mul] <;>
    ring_nf <;> norm_num [hr, hs] <;> ring

set_option maxHeartbeats 1200000 in
-- Check the tensor difference on the two odd Dicke columns entrywise.
private theorem oneThreeDicke_action (r s a d b : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    (activeQubit a d b ⊗ₖ symmetricTriple s a d b -
        activeQubit a d (-b) ⊗ₖ symmetricTriple s a d (-b)) * oneThreeOdd s =
      oneThreeEven r * spinTwoTable (r*s) a d b := by
  ext ⟨i, j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [activeQubit, symmetricTriple, oneThreeOdd, oneThreeEven, spinTwoTable,
      Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      finProdFinEquiv, smul_eq_mul] <;>
    ring_nf <;> norm_num [hr, hs] <;> ring

/-- The even-to-odd spin-two block of the actual compressed \(1|3\) difference. -/
theorem oneThreeDifference_spinTwo (a d b : ℝ) :
    oneThreeDifference a d b * oneThreeOdd (Real.sqrt 3) =
      oneThreeEven (Real.sqrt 2) * spinTwoBlock a d b := by
  simpa only [oneThreeDifference, sqrtTwo_mul_sqrtThree, spinTwoTable, spinTwoBlock] using
    oneThreeDicke_action (Real.sqrt 2) (Real.sqrt 3) a d b
      (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))

/-- The same spin-two block occurs in the actual compressed \(2|2\) difference. -/
theorem twoTwoDifference_spinTwo (a d b : ℝ) :
    twoTwoDifference a d b * twoTwoOdd (Real.sqrt 2) =
      twoTwoEven (Real.sqrt 2) (Real.sqrt 3) * spinTwoBlock a d b := by
  simpa only [twoTwoDifference, sqrtTwo_mul_sqrtThree, spinTwoTable, spinTwoBlock] using
    twoTwoDicke_action (Real.sqrt 2) (Real.sqrt 3) a d b
      (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))

set_option maxHeartbeats 1200000 in
-- Compute the spin-one action on its three coupled basis columns.
private theorem twoTwoAlt_action (r a d b : ℝ) (hr : r ^ 2 = 2) :
    (symmetricPair r a d b ⊗ₖ symmetricPair r a d b -
        symmetricPair r a d (-b) ⊗ₖ symmetricPair r a d (-b)) * twoTwoAlt r =
      twoTwoAlt r * ((2 * r * b * (a * d - b ^ 2)) • spinOneSign a d) := by
  ext ⟨i, j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [symmetricPair, twoTwoAlt, spinOneSign, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv, smul_eq_mul] <;>
    ring_nf <;> norm_num [hr] <;> ring

set_option maxHeartbeats 1200000 in
-- Compute the spin-one action on its three coupled basis columns.
private theorem oneThreeAlt_action (r s a d b : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    (activeQubit a d b ⊗ₖ symmetricTriple s a d b -
        activeQubit a d (-b) ⊗ₖ symmetricTriple s a d (-b)) * oneThreeAlt r s =
      oneThreeAlt r s * ((2 * r * b * (a * d - b ^ 2)) • spinOneSign a d) := by
  ext ⟨i, j⟩ k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [activeQubit, symmetricTriple, oneThreeAlt, spinOneSign, Matrix.kroneckerMap_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv, smul_eq_mul] <;>
    ring_nf <;> norm_num [hr, hs] <;> ring

/-- The physical spin-one block for the balanced partition. -/
theorem twoTwoDifference_spinOne (a d b : ℝ) :
    twoTwoDifference a d b * twoTwoAlt (Real.sqrt 2) =
      twoTwoAlt (Real.sqrt 2) * ((2 * Real.sqrt 2 * b * (a * d - b ^ 2)) • spinOneSign a d) :=
  twoTwoAlt_action (Real.sqrt 2) a d b (Real.sq_sqrt (by norm_num))

/-- The physical spin-one block for the unbalanced partition. -/
theorem oneThreeDifference_spinOne (a d b : ℝ) :
    oneThreeDifference a d b * oneThreeAlt (Real.sqrt 2) (Real.sqrt 3) =
      oneThreeAlt (Real.sqrt 2) (Real.sqrt 3) *
        ((2 * Real.sqrt 2 * b * (a * d - b ^ 2)) • spinOneSign a d) :=
  oneThreeAlt_action (Real.sqrt 2) (Real.sqrt 3) a d b
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))

/-- The common block has a real rectangular polar factor throughout the mixed interior. -/
theorem spinTwoBlock_polar_exists (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d) :
    ∃ (U : Matrix (Fin 3) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ),
      Uᵀ * U = 1 ∧ H.PosDef ∧ spinTwoBlock a d b = U * H := by
  let B := spinTwoBlock a d b
  let w : Fin 3 → ℝ := fun i => B i 0
  let v : Fin 3 → ℝ := fun i => B i 1
  have haPos : 0 < a := hd.trans ha
  have hCross : w ⨯₃ v ≠ 0 := by
    change (fun i => spinTwoBlock a d b i 0) ⨯₃ (fun i => spinTwoBlock a d b i 1) ≠ 0
    rw [spinTwoBlock_cross]
    intro he
    have hz := congrFun he 0
    change ((2 * b) ^ 2 * (2 * (a*d-b^2) * (a*d+b^2))) * (Real.sqrt 6 * d ^ 2) = 0 at hz
    exact (show 0 < ((2*b)^2 * (2*(a*d-b^2)*(a*d+b^2))) * (Real.sqrt 6*d^2) by
      positivity).ne' hz
  have hIndependent := crossProduct_ne_zero_iff_linearIndependent.mp hCross
  have hInjective : Function.Injective B.mulVec := by
    intro x y he
    have hzero : B *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
    have hc : (x 0 - y 0) • w + (x 1 - y 1) • v = 0 := by
      funext i
      simpa only [w, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (x 0 - y 0),
        mul_comm (x 1 - y 1), Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply] using
        congrFun hzero i
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.mp hIndependent _ _ hc
    funext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  have hGram : (Bᴴ * B).PosDef := Matrix.PosDef.conjTranspose_mul_self B hInjective
  let H := CFC.sqrt (Bᴴ * B)
  have hH : H.PosSemidef := (CFC.sqrt_nonneg (Bᴴ * B)).posSemidef
  have hSq : H * H = Bᴴ * B := by
    simpa only [H, pow_two] using CFC.sq_sqrt (Bᴴ * B) hGram.posSemidef.nonneg
  have hDet : 0 < H.det := by
    have he := congrArg Matrix.det hSq
    rw [Matrix.det_mul] at he
    exact lt_of_le_of_ne hH.det_nonneg (by
      intro hz
      rw [← hz, zero_mul] at he
      exact hGram.det_pos.ne he)
  have hUnit : IsUnit H.det := isUnit_iff_ne_zero.mpr hDet.ne'
  have hDef : H.PosDef := hH.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det H).mpr hUnit)
  let U := B * H⁻¹
  refine ⟨U, H, ?_, hDef, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial, show U = B * H⁻¹ from rfl,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hH.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← hSq,
      Matrix.mul_assoc H H, Matrix.mul_nonsing_inv _ hUnit, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hUnit]
  · exact (Matrix.nonsing_inv_mul_cancel_right H B hUnit).symm

private theorem twoTwo_supported_entries (r s f g : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3)
    (U : Matrix (Fin 3) (Fin 2) ℝ) (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ)
    (hSymm : A.IsSymm)
    (hSwap : ∀ i j : Fin 3 × Fin 3, A i.swap j.swap = A i j)
    (hSymmetricOdd : A * twoTwoOdd r = twoTwoEven r s * U)
    (hAlternatingEven : A *ᵥ (fun i => twoTwoAlt r i 1) = twoTwoAlt r *ᵥ ![f, 0, g])
    (hFixed : firstTranspose A = A) :
    r * s * U 0 1 - U 1 0 = -s * f ∧ r * s * U 2 0 - U 1 1 = -s * g := by
  have h₁ := congrFun (congrFun hSymmetricOdd (0,0)) 1
  have h₂ := congrFun (congrFun hSymmetricOdd (2,2)) 0
  have h₃ := congrFun (congrFun hSymmetricOdd (0,2)) 0
  have h₄ := congrFun (congrFun hSymmetricOdd (0,2)) 1
  have h₅ := congrFun hAlternatingEven (1,0)
  have h₆ := congrFun hAlternatingEven (2,1)
  norm_num [twoTwoOdd, twoTwoEven, twoTwoAlt, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fintype.sum_prod_type, finProdFinEquiv] at h₁ h₂ h₃ h₄ h₅ h₆
  have hEq (i j : Fin 3 × Fin 3) : A i j = A j i := hSymm.apply j i
  have hswap₁ : A (0,0) (2,1) = A (0,0) (1,2) := hSwap (0,0) (1,2)
  have hswap₂ : A (2,2) (1,0) = A (2,2) (0,1) := hSwap (2,2) (0,1)
  have hswap₃ : A (1,0) (2,0) = A (0,1) (0,2) := hSwap (0,1) (0,2)
  have hswap₄ : A (2,1) (2,0) = A (1,2) (0,2) := hSwap (1,2) (0,2)
  have hf₁ : A (1,0) (0,2) = A (0,0) (1,2) := congrFun (congrFun hFixed (0,0)) (1,2)
  have hf₂ : A (2,1) (0,2) = A (0,1) (2,2) := congrFun (congrFun hFixed (0,1)) (2,2)
  rw [hswap₁] at h₁
  rw [hswap₂, hEq (2,2) (0,1)] at h₂
  rw [hEq (0,2) (0,1), hEq (0,2) (1,0)] at h₃
  rw [hEq (0,2) (1,2), hEq (0,2) (2,1)] at h₄
  rw [hswap₃, hf₁] at h₅
  rw [hswap₄, hf₂] at h₆
  rw [hf₁] at h₃
  rw [hf₂] at h₄
  constructor
  · linear_combination r*s*(h₃+h₅-h₁) + (s ^ 2 * U 1 0 / 6 - s * f / 2) * hr + U 1 0 / 3 * hs
  · linear_combination r*s*(h₄+h₆-h₂) + (s ^ 2 * U 1 1 / 6 - s * g / 2) * hr + U 1 1 / 3 * hs

/-- The balanced-cut obstruction applies to any swap-invariant sign with the
prescribed action on the symmetric odd and alternating even support columns. -/
theorem twoTwo_supportedSign_not_fixed (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d) (U : Matrix (Fin 3) (Fin 2) ℝ)
    (hIsometry : Uᵀ * U = 1) (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef)
    (hPolar : spinTwoBlock a d b = U * H)
    (A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) (hSymm : A.IsSymm)
    (hSwap : ∀ i j : Fin 3 × Fin 3, A i.swap j.swap = A i j)
    (hSymmetricOdd : A * twoTwoOdd (Real.sqrt 2) =
      twoTwoEven (Real.sqrt 2) (Real.sqrt 3) * U)
    (hAlternatingEven : A *ᵥ (fun i => twoTwoAlt (Real.sqrt 2) i 1) =
      twoTwoAlt (Real.sqrt 2) *ᵥ ![a / spinOneLength a d, 0, d / spinOneLength a d]) :
    firstTranspose A ≠ A := by
  intro hFixed
  have he := twoTwo_supported_entries _ _ _ _ (Real.sq_sqrt (by norm_num))
    (Real.sq_sqrt (by norm_num)) U A hSymm hSwap hSymmetricOdd hAlternatingEven hFixed
  rw [sqrtTwo_mul_sqrtThree] at he
  exact polarFrame_obstruction a d hd ha U hIsometry
    (polar_orientation a d b hd ha hb hMixed U hIsometry H hH.det_pos hPolar)
    (by simpa [mul_div_assoc, neg_div] using he)

set_option maxHeartbeats 3500000 in
-- Expand the balanced density difference in the two coupled nonzero spin sectors.
private theorem twoTwo_sectors (r s a d b : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    symmetricPair r a d b ⊗ₖ symmetricPair r a d b -
        symmetricPair r a d (-b) ⊗ₖ symmetricPair r a d (-b) =
      coupledSign (twoTwoEven r s) (twoTwoOdd r) (twoTwoAlt r)
        (2 * r * b * (a * d - b ^ 2) * a) (2 * r * b * (a * d - b ^ 2) * d)
        (spinTwoTable (r*s) a d b) := by
  have hr3 : r ^ 3 = 2 * r := by linear_combination r * hr
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [symmetricPair, coupledSign, twoTwoEven, twoTwoOdd, twoTwoAlt, spinOneSign, spinTwoTable,
      Matrix.kroneckerMap_apply, Matrix.mul_apply, Fin.sum_univ_succ, finProdFinEquiv, smul_eq_mul] <;>
    ring_nf <;> norm_num [hr, hr3, hs] <;> ring

private def chiralPair {n m : Type} [Fintype m]
    (X Y : Matrix n m ℝ) (H : Matrix m m ℝ) : Matrix n n ℝ :=
  X * H * Yᵀ + (X * H * Yᵀ)ᵀ

private theorem chiralPair_split {n m : Type} [Fintype m]
    (X Y : Matrix n m ℝ) (H : Matrix m m ℝ) (hH : H.IsSymm) :
    let P := (Real.sqrt 2 / 2) • (X + Y)
    let Q := (Real.sqrt 2 / 2) • (X - Y)
    chiralPair X Y H = P * H * Pᴴ - Q * H * Qᴴ := by
  have hScale : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  dsimp only
  simp only [chiralPair, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_transpose, hH.eq, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_two, hScale]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
  module

private theorem zero_of_rectangular_compression {n m : Type} [Fintype n] [Fintype m]
    {E : Matrix n n ℝ} {P : Matrix n m ℝ} (hE : E.PosSemidef)
    (hzero : Pᴴ * E * P = 0) : E * P = 0 := by
  classical
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  change E = Yᴴ * Y at hY
  have hnorm : (Y * P)ᴴ * (Y * P) = 0 := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Pᴴ, ← hY, hzero]
  have hYP := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hnorm]; simp)
  rw [hY, Matrix.mul_assoc, hYP, Matrix.mul_zero]

private theorem trace_pair_real {m : Type} [Fintype m] [DecidableEq m]
    {K E : Matrix m m ℝ} (hK : K.PosDef) (hE : E.PosSemidef) :
    0 ≤ (K * E).trace ∧ ((K * E).trace = 0 → E = 0) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hK.posSemidef.nonneg
  change K = Rᴴ * R at hR
  have hUnit : IsUnit R.det := by
    rw [isUnit_iff_ne_zero]
    intro hz
    have he := congrArg Matrix.det hR
    rw [Matrix.det_mul, hz, mul_zero] at he
    exact hK.det_pos.ne' he
  have ht : (K * E).trace = (R * E * Rᴴ).trace := by
    rw [hR, Matrix.mul_assoc Rᴴ R E, Matrix.trace_mul_comm]
  have hpos := hE.mul_mul_conjTranspose_same R
  refine ⟨ht.symm ▸ hpos.trace_nonneg, fun hz => ?_⟩
  have hzero := hpos.trace_eq_zero_iff.mp (ht ▸ hz)
  have h := congrArg (fun M => R⁻¹ * M * (Rᴴ)⁻¹) hzero
  have hUnit' : IsUnit Rᴴ.det := by simpa [Matrix.det_conjTranspose] using hUnit
  change R⁻¹ * (R * E * Rᴴ) * (Rᴴ)⁻¹ = R⁻¹ * 0 * (Rᴴ)⁻¹ at h
  rw [← Matrix.mul_assoc R⁻¹, Matrix.nonsing_inv_mul_cancel_left R E hUnit,
    Matrix.mul_nonsing_inv_cancel_right _ _ hUnit', Matrix.mul_zero, Matrix.zero_mul] at h
  exact h

private theorem effect_saturates_frames {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (P Q : Matrix n m ℝ) (K : Matrix m m ℝ) (hK : K.PosDef)
    (hP : Pᴴ * P = 1)
    (F : Matrix n n ℝ) (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef) :
    (F * (P * K * Pᴴ - Q * K * Qᴴ)).trace ≤ K.trace ∧
      ((F * (P * K * Pᴴ - Q * K * Qᴴ)).trace = K.trace →
        F * P = P ∧ F * Q = 0) := by
  let E := Pᴴ * (1 - F) * P
  let G := Qᴴ * F * Q
  have hE := hFc.conjTranspose_mul_mul_same P
  have hG := hF.conjTranspose_mul_mul_same Q
  have he := trace_pair_real hK hE
  have hg := trace_pair_real hK hG
  change 0 ≤ (K * E).trace ∧ ((K * E).trace = 0 → E = 0) at he
  change 0 ≤ (K * G).trace ∧ ((K * G).trace = 0 → G = 0) at hg
  have traceCycle (X : Matrix n n ℝ) (V : Matrix n m ℝ) :
      (K * (Vᴴ * X * V)).trace = (X * (V * K * Vᴴ)).trace := by
    rw [Matrix.trace_mul_cycle' K (Vᴴ * X) V, ← Matrix.mul_assoc K Vᴴ X,
      ← Matrix.mul_assoc V (K * Vᴴ) X, ← Matrix.mul_assoc V K Vᴴ,
      Matrix.trace_mul_comm]
  have hpt : (P * K * Pᴴ).trace = K.trace := by
    rw [Matrix.trace_mul_cycle, hP, Matrix.one_mul]
  have hgap : K.trace - (F * (P * K * Pᴴ - Q * K * Qᴴ)).trace =
      (K * E).trace + (K * G).trace := by
    dsimp [E, G]
    rw [traceCycle, traceCycle, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, hpt]
    ring
  refine ⟨by linarith [he.1, hg.1], fun hz => ?_⟩
  have hzeroE : E = 0 := he.2 (by linarith [he.1, hg.1])
  have hzeroG : G = 0 := hg.2 (by linarith [he.1, hg.1])
  have hFP := zero_of_rectangular_compression hFc hzeroE
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hFP
  exact ⟨hFP.symm, zero_of_rectangular_compression hF hzeroG⟩

private theorem chiral_frames_gram {n m : Type} [Fintype n] [DecidableEq m]
    (X Y : Matrix n m ℝ) (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (hXY : Xᵀ * Y = 0) :
    let P := (Real.sqrt 2 / 2) • (X + Y)
    let Q := (Real.sqrt 2 / 2) • (X - Y)
    Pᴴ * P = 1 ∧ Pᴴ * Q = 0 := by
  have hYX : Yᵀ * X = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hXY
  have hScale : (Real.sqrt 2 / 2)^2 = 1/2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  dsimp only
  constructor <;>
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
      Matrix.transpose_add] <;>
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hScale] <;>
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, hX, hY, hXY, hYX] <;> module

set_option maxHeartbeats 2800000 in
-- Check the six Gram blocks of the even, odd and alternating columns.
private theorem twoTwo_gram (r s : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    let E := twoTwoEven r s
    let O := twoTwoOdd r
    let A := twoTwoAlt r
    Eᵀ * E = 1 ∧ Oᵀ * O = 1 ∧ Aᵀ * A = 1 ∧
      Eᵀ * O = 0 ∧ Eᵀ * A = 0 ∧ Oᵀ * A = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       norm_num [twoTwoEven, twoTwoOdd, twoTwoAlt, Matrix.mul_apply, Matrix.transpose_apply,
         Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv] <;>
       ring_nf <;> norm_num [hr, hs])

private theorem balanced_weight_column (a d : ℝ) (hd : 0 < d) :
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    Jᵀ * J = 1 ∧ Wᵀ * W = 1 ∧ Jᵀ * W = 0 := by
  have hs : spinOneLength a d ^ 2 = a ^ 2 + d ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hn : 0 < spinOneLength a d := Real.sqrt_pos.2 (by positivity)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Matrix.one_apply]
  field_simp [hn.ne']
  linear_combination -hs

private theorem blockDiag_posDef {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  let := hA.isUnit.invertible
  have h := (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix m n ℝ) B hA).mpr (by simpa using hB.posSemidef)
  exact h.posDef_iff_isUnit.mpr (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA.isUnit, hB.isUnit⟩)

private theorem coupled_balanced_certificate (a d b : ℝ) (hd : 0 < d) (hb : 0 < b)
    (hMixed : b ^ 2 < a * d) (U : Matrix (Fin 3) (Fin 2) ℝ) (hU : Uᵀ * U = 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (hB : spinTwoBlock a d b = U * H) :
    let E := twoTwoEven (Real.sqrt 2) (Real.sqrt 3)
    let O := twoTwoOdd (Real.sqrt 2)
    let A := twoTwoAlt (Real.sqrt 2)
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    let X := Matrix.fromCols (E * U) (A * J)
    let Y := Matrix.fromCols O (A * W)
    let k := 2 * Real.sqrt 2 * b * (a * d - b ^ 2) * spinOneLength a d
    let K := Matrix.fromBlocks H 0 0 ((k • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    Xᵀ * X = 1 ∧ Yᵀ * Y = 1 ∧ Xᵀ * Y = 0 ∧ K.PosDef ∧
      twoTwoDifference a d b = chiralPair X Y K := by
  dsimp only
  let r := Real.sqrt (2 : ℝ)
  let s := Real.sqrt (3 : ℝ)
  let h := spinOneLength a d
  let k := 2 * r * b * (a*d-b^2) * h
  let E := twoTwoEven r s
  let O := twoTwoOdd r
  let A := twoTwoAlt r
  let J : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
  let W : Matrix (Fin 3) (Fin 1) ℝ := !![a/h; 0; d/h]
  let X := Matrix.fromCols (E * U) (A * J)
  let Y := Matrix.fromCols O (A * W)
  let K₁ := k • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let K := Matrix.fromBlocks H 0 0 K₁
  change Xᵀ * X = 1 ∧ Yᵀ * Y = 1 ∧ Xᵀ * Y = 0 ∧ K.PosDef ∧
    twoTwoDifference a d b = chiralPair X Y K
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hE, hO, hA, hEO, hEA, hOA⟩ := twoTwo_gram r s hr hs
  change Eᵀ * E = 1 at hE
  change Oᵀ * O = 1 at hO
  change Aᵀ * A = 1 at hA
  change Eᵀ * O = 0 at hEO
  change Eᵀ * A = 0 at hEA
  change Oᵀ * A = 0 at hOA
  have hAE : Aᵀ * E = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hEA
  have hAO : Aᵀ * O = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hOA
  have hJ : Jᵀ * J = 1 := (balanced_weight_column a d hd).1
  have hW : Wᵀ * W = 1 := (balanced_weight_column a d hd).2.1
  have hJW : Jᵀ * W = 0 := (balanced_weight_column a d hd).2.2
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have hk : 0 < k := by dsimp [k]; positivity
  have hK₁ : K₁.PosDef := by
    simpa only [K₁] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul hk
  refine ⟨?_, ?_, ?_, blockDiag_posDef hH hK₁, ?_⟩
  · simp only [X, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, ← Matrix.mul_assoc Aᵀ, hE, hA, hEA, hAE,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, hU, hJ, Matrix.fromBlocks_one]
  · simp only [Y, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Oᵀ,
      hO, hA, hOA, hAO,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, hW, Matrix.fromBlocks_one]
  · simp only [X, Y, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, ← Matrix.mul_assoc Aᵀ, hEO, hEA, hAO, hA,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, hJW, Matrix.fromBlocks_zero]
  · have hsmall :
        J * K₁ * Wᵀ + (J * K₁ * Wᵀ)ᵀ =
          spinOneSign (2*r*b*(a*d-b^2)*a) (2*r*b*(a*d-b^2)*d) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [J, K₁, W, k, spinOneSign, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.one_apply, Fin.sum_univ_one, Matrix.vecMul, dotProduct, Matrix.head_cons,
          Matrix.tail_cons, smul_eq_mul, hh.ne'] <;>
        field_simp [hh.ne'] <;> ring
    have hactual := twoTwo_sectors r s a d b hr hs
    change twoTwoDifference a d b = coupledSign E O A _ _ (spinTwoTable (r*s) a d b) at hactual
    have ht : r * s = Real.sqrt 6 := sqrtTwo_mul_sqrtThree
    rw [ht, show spinTwoTable (Real.sqrt 6) a d b = spinTwoBlock a d b from rfl, hB] at hactual
    rw [hactual]
    simp only [chiralPair, X, Y, K, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
      coupledSign, Matrix.transpose_add, Matrix.transpose_mul]
    rw [← hsmall]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    abel

private theorem frame_projection {n m : Type} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (P Q : Matrix n m ℝ) (hP : Pᴴ * P = 1) (hPQ : Pᴴ * Q = 0)
    (K : Matrix m m ℝ) :
    let F := P * Pᴴ
    F.PosSemidef ∧ (1 - F).PosSemidef ∧
      (F * (P * K * Pᴴ - Q * K * Qᴴ)).trace = K.trace := by
  dsimp only
  let F := P * Pᴴ
  have hFP : F * P = P := by
    change (P * Pᴴ) * P = P
    rw [Matrix.mul_assoc, hP, Matrix.mul_one]
  have hFQ : F * Q = 0 := by
    change (P * Pᴴ) * Q = 0
    rw [Matrix.mul_assoc, hPQ, Matrix.mul_zero]
  have hFF : F * F = F := by rw [show F = P * Pᴴ from rfl, ← Matrix.mul_assoc, hFP]
  have hFH : Fᴴ = F := by simp [F, Matrix.conjTranspose_mul]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose P, ?_, ?_⟩
  · have hz : (1 - F)ᴴ * (1 - F) = 1 - F := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hFH]
      noncomm_ring [hFF]
    rw [← hz]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - F)
  · change (F * (P * K * Pᴴ - Q * K * Qᴴ)).trace = _
    rw [Matrix.mul_sub, ← Matrix.mul_assoc F (P * K), ← Matrix.mul_assoc F P, hFP,
      ← Matrix.mul_assoc F (Q * K), ← Matrix.mul_assoc F Q, hFQ, Matrix.zero_mul,
      Matrix.zero_mul, sub_zero, Matrix.trace_mul_cycle, hP, Matrix.one_mul]

private theorem twoTwo_real_fixed_effect_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) (hF : F.PosSemidef)
    (hFc : (1 - F).PosSemidef)
    (hSwap : ∀ i j : Fin 3 × Fin 3, F i.swap j.swap = F i j)
    (hΓ : firstTranspose F = F) :
    ∃ G : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * twoTwoDifference a d b).trace < (G * twoTwoDifference a d b).trace := by
  obtain ⟨U, H, hU, hH, hB⟩ := spinTwoBlock_polar_exists a d b hd ha hb hMixed
  let E := twoTwoEven (Real.sqrt 2) (Real.sqrt 3)
  let O := twoTwoOdd (Real.sqrt 2)
  let T := twoTwoAlt (Real.sqrt 2)
  let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
  let W : Matrix (Fin 3) (Fin 1) ℝ :=
    !![a / spinOneLength a d; 0; d / spinOneLength a d]
  let X := Matrix.fromCols (E * U) (T * J)
  let Y := Matrix.fromCols O (T * W)
  let k := 2 * Real.sqrt 2 * b * (a * d - b ^ 2) * spinOneLength a d
  let K := Matrix.fromBlocks H 0 0 (k • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let P := (Real.sqrt 2 / 2) • (X + Y)
  let Q := (Real.sqrt 2 / 2) • (X - Y)
  have hc : Xᵀ * X = 1 ∧ Yᵀ * Y = 1 ∧ Xᵀ * Y = 0 ∧ K.PosDef ∧
      twoTwoDifference a d b = chiralPair X Y K :=
    coupled_balanced_certificate a d b hd hb hMixed U hU H hH hB
  obtain ⟨hX, hY, hXY, hK, hD⟩ := hc
  have hKsym : K.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hK.isHermitian.eq
  have hPQD : twoTwoDifference a d b = P * K * Pᴴ - Q * K * Qᴴ :=
    hD.trans (chiralPair_split X Y K hKsym)
  have hGram : Pᴴ * P = 1 ∧ Pᴴ * Q = 0 := chiral_frames_gram X Y hX hY hXY
  obtain ⟨hP, hPQ⟩ := hGram
  obtain ⟨hG, hGc, hvalue⟩ := frame_projection P Q hP hPQ K
  have hSat := effect_saturates_frames P Q K hK hP F hF hFc
  refine ⟨P * Pᴴ, hG, hGc, ?_⟩
  rw [hPQD, hvalue]
  refine lt_of_le_of_ne hSat.1 (fun he => ?_)
  obtain ⟨hFP, hFQ⟩ := hSat.2 he
  let S := (2 : ℝ) • F - 1
  have hSP : S * P = P := by
    simp [S, Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, hFP, two_smul]
  have hSQ : S * Q = -Q := by
    simp [S, Matrix.sub_mul, Matrix.smul_mul, hFQ]
  have hr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hpq : P + Q = Real.sqrt 2 • X := by dsimp [P, Q]; module
  have hpq' : P - Q = Real.sqrt 2 • Y := by dsimp [P, Q]; module
  have hSX : S * X = Y := by
    apply smul_right_injective _ hr
    change Real.sqrt 2 • (S * X) = Real.sqrt 2 • Y
    rw [← Matrix.mul_smul, ← hpq, Matrix.mul_add, hSP, hSQ, ← sub_eq_add_neg, hpq']
  have hSY : S * Y = X := by
    apply smul_right_injective _ hr
    change Real.sqrt 2 • (S * Y) = Real.sqrt 2 • X
    rw [← Matrix.mul_smul, ← hpq', Matrix.mul_sub, hSP, hSQ, sub_neg_eq_add, hpq]
  have hSymm : S.IsSymm := by
    have hFt : Fᵀ = F := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hF.isHermitian.eq
    simp [Matrix.IsSymm, S, hFt]
  have hSwapS (i j : Fin 3 × Fin 3) : S i.swap j.swap = S i j := by
    simp only [S, Matrix.sub_apply, Matrix.smul_apply, hSwap, Matrix.one_apply]
    simp [Prod.swap_inj]
  have hΓS : firstTranspose S = S := by
    ext i j
    have e := congrFun (congrFun hΓ i) j
    change F (j.1, i.2) (i.1, j.2) = F i j at e
    simp only [S, firstTranspose, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      e, Matrix.one_apply, Prod.mk.injEq]
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    simp [eq_comm (a := j₁) (b := i₁)]
  have hOdd : S * O = E * U := by
    have e := congrArg Matrix.toCols₁ hSY
    simpa only [Y, X, Matrix.mul_fromCols, Matrix.toCols₁_fromCols] using e
  have hAlt : S *ᵥ (fun i => T i 1) =
      T *ᵥ ![a / spinOneLength a d, 0, d / spinOneLength a d] := by
    have e := congrArg (fun N : Matrix (Fin 3 × Fin 3) (Fin 2 ⊕ Fin 1) ℝ =>
      fun i => N i (Sum.inr 0)) hSX
    have hW : (fun i => W i 0) = ![a / spinOneLength a d, 0, d / spinOneLength a d] := by
      funext i
      fin_cases i <;> rfl
    have hTJ : (fun i => (T * J) i 0) = fun i => T i 1 := by
      funext i
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_succ]
    change (fun i => (S * (T * J)) i 0) = fun i => (T * W) i 0 at e
    rw [← hW, ← hTJ]
    exact e
  exact (twoTwo_supportedSign_not_fixed a d b hd ha hb hMixed U hU H hH hB
    S hSymm hSwapS hOdd hAlt) hΓS

private def swapFactors {m : Type} (F : Matrix (m × m) (m × m) ℝ) : Matrix (m × m) (m × m) ℝ :=
  F.submatrix Prod.swap Prod.swap

private theorem firstTranspose_trace {ι κ : Type} [Fintype ι] [Fintype κ]
    (F D : Matrix (ι × κ) (ι × κ) ℝ) :
    (firstTranspose F * D).trace = (F * firstTranspose D).trace := by
  let M (a c : ι) (b d : κ) : ℝ := F (c,b) (a,d) * D (c,d) (a,b)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    firstTranspose, Matrix.of_apply]
  change (∑ a, ∑ b, ∑ c, ∑ d, M a c b d) = ∑ a, ∑ b, ∑ c, ∑ d, M c a b d
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, M a c b d :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, ∑ d, M a c b d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem twoTwoDifference_invariant (a d b : ℝ) :
    firstTranspose (twoTwoDifference a d b) = twoTwoDifference a d b ∧
      swapFactors (twoTwoDifference a d b) = twoTwoDifference a d b := by
  have hPair (t : ℝ) (i j : Fin 3) :
      symmetricPair (Real.sqrt 2) a d t i j = symmetricPair (Real.sqrt 2) a d t j i := by
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · ext i j
    simp only [firstTranspose, twoTwoDifference, Matrix.of_apply, Matrix.sub_apply,
      Matrix.kroneckerMap_apply]
    rw [hPair b j.1 i.1, hPair (-b) j.1 i.1]
  · ext i j
    simp only [swapFactors, twoTwoDifference, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm _ (symmetricPair (Real.sqrt 2) a d b i.1 j.1),
      mul_comm _ (symmetricPair (Real.sqrt 2) a d (-b) i.1 j.1)]

private theorem average_ppt_sign {m : Type} [Fintype m] [DecidableEq m]
    (F D : Matrix (m × m) (m × m) ℝ) (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hΓ : (firstTranspose F).PosSemidef) (hΓc : (1 - firstTranspose F).PosSemidef)
    (hDΓ : firstTranspose D = D) (hDS : swapFactors D = D) :
    ∃ G : Matrix (m × m) (m × m) ℝ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (∀ i j : m × m, G i.swap j.swap = G i j) ∧ firstTranspose G = G ∧
      (G * D).trace = (F * D).trace := by
  let c : ℝ := 1/2
  have hc : 0 ≤ c := by norm_num [c]
  let H := c • (F + firstTranspose F)
  have hH : H.PosSemidef := (hF.add hΓ).smul hc
  have hHc : (1 - H).PosSemidef := by
    have he : 1 - H = c • ((1 - F) + (1 - firstTranspose F)) := by dsimp [H, c]; module
    rw [he]
    exact (hFc.add hΓc).smul hc
  have hHΓ : firstTranspose H = H := by
    ext i j
    simp only [firstTranspose, H, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply]
    rw [add_comm]
  let G := c • (H + swapFactors H)
  have hG : G.PosSemidef := (hH.add (hH.submatrix Prod.swap)).smul hc
  have hGc : (1 - G).PosSemidef := by
    have he : 1 - G = c • ((1 - H) + (1 - swapFactors H)) := by dsimp [G, c]; module
    have hm : (1 - swapFactors H).PosSemidef := by
      have hs := hHc.submatrix Prod.swap
      change ((1 - H).submatrix Prod.swap Prod.swap).PosSemidef at hs
      have he : (1 - H).submatrix Prod.swap Prod.swap = 1 - swapFactors H := by
        ext i j
        simp [swapFactors, Matrix.one_apply, Prod.swap_inj]
      exact he ▸ hs
    rw [he]
    exact (hHc.add hm).smul hc
  refine ⟨G, hG, hGc, ?_, ?_, ?_⟩
  · intro i j
    simp [G, swapFactors, Matrix.submatrix_apply, add_comm]
  · have hHs (i j : m × m) : H i j = H j i := hH.isHermitian.apply j i
    have hSΓ : firstTranspose (swapFactors H) = swapFactors H := by
      ext i j
      have e := congrFun (congrFun hHΓ i.swap) j.swap
      change H (j.2,i.1) (i.2,j.1) = H i.swap j.swap at e
      change H (i.2,j.1) (j.2,i.1) = H i.swap j.swap
      rw [hHs, e]
    ext i j
    have e₁ := congrFun (congrFun hHΓ i) j
    have e₂ := congrFun (congrFun hSΓ i) j
    change H (j.1,i.2) (i.1,j.2) = H i j at e₁
    change swapFactors H (j.1,i.2) (i.1,j.2) = swapFactors H i j at e₂
    simp [G, firstTranspose, e₁, e₂]
  · have hs : (swapFactors H * D).trace = (H * D).trace := by
      let e : m × m ≃ m × m := Equiv.prodComm m m
      have he : swapFactors H * swapFactors D = swapFactors (H * D) :=
        Matrix.submatrix_mul_equiv H D e e e
      calc
        _ = (swapFactors H * swapFactors D).trace := by rw [hDS]
        _ = (swapFactors (H * D)).trace := by rw [he]
        _ = (H * D).trace := e.sum_comp (fun i => (H * D) i i)
    simp only [G, H, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      hs, firstTranspose_trace, hDΓ]
    simp [c, smul_eq_mul] <;> ring

/-- Every balanced-cut real PPT effect on the compressed block admits
a strictly better unrestricted effect throughout the mixed interior. -/
theorem twoTwo_real_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) (hF : F.PosSemidef)
    (hFc : (1 - F).PosSemidef) (hΓ : (firstTranspose F).PosSemidef)
    (hΓc : (1 - firstTranspose F).PosSemidef) :
    ∃ G : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * twoTwoDifference a d b).trace < (G * twoTwoDifference a d b).trace := by
  obtain ⟨hDΓ, hDS⟩ := twoTwoDifference_invariant a d b
  obtain ⟨F', hF', hF'c, hSwap, hFix, hVal⟩ :=
    average_ppt_sign F (twoTwoDifference a d b) hF hFc hΓ hΓc hDΓ hDS
  rw [← hVal]
  exact twoTwo_real_fixed_effect_strict a d b hd ha hb hMixed F' hF' hF'c hSwap hFix

private theorem re_posSemidef {n : Type} [Fintype n] {F : Matrix n n ℂ}
    (hF : F.PosSemidef) : (F.map Complex.re).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    have he := congrArg Complex.re (hF.isHermitian.apply i j)
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_re] using he
  · intro v
    have h := hF.re_dotProduct_nonneg (fun i => (v i : ℂ))
    simpa [Matrix.mulVec, dotProduct, Complex.star_def, Complex.mul_re] using h

private theorem ofReal_posSemidef {n : Type} [Fintype n] {F : Matrix n n ℝ}
    (hF : F.PosSemidef) : (F.map Complex.ofReal).PosSemidef := by
  classical
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg
  change F = Yᴴ * Y at hY
  have hm : F.map Complex.ofReal = (Y.map Complex.ofReal)ᴴ * (Y.map Complex.ofReal) := by
    rw [hY]
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
  rw [hm]
  open scoped ComplexOrder in
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem re_effect_complement {n : Type} [DecidableEq n] (F : Matrix n n ℂ) :
    (1 - F).map Complex.re = 1 - F.map Complex.re := by
  ext i j
  by_cases he : i = j <;> simp [Matrix.one_apply, he]

private theorem ofReal_effect_complement {n : Type} [DecidableEq n] (F : Matrix n n ℝ) :
    (1 - F).map Complex.ofReal = 1 - F.map Complex.ofReal := by
  ext i j
  by_cases he : i = j <;> simp [Matrix.one_apply, he]

private theorem trace_re_real_right {n : Type} [Fintype n]
    (F : Matrix n n ℂ) (D : Matrix n n ℝ) :
    (F * D.map Complex.ofReal).trace.re = ((F.map Complex.re) * D).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.mul_re]

/-- Transpose the first subsystem in the complex product basis. -/
abbrev firstTransposeComplex {ι κ : Type} (F : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun i j => F (j.1, i.2) (i.1, j.2)

/-- No complex PPT effect attains the unrestricted optimum on the balanced
four-copy compressed block. The witness is an unrestricted binary effect. -/
theorem twoTwo_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (hF : F.PosSemidef)
    (hFc : (1 - F).PosSemidef) (hΓ : (firstTransposeComplex F).PosSemidef)
    (hΓc : (1 - firstTransposeComplex F).PosSemidef) :
    let D := (twoTwoDifference a d b).map Complex.ofReal
    ∃ G : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * D).trace.re < (G * D).trace.re := by
  have hF'c : (1 - F.map Complex.re).PosSemidef := re_effect_complement F ▸ re_posSemidef hFc
  have hΓ'c : (1 - firstTranspose (F.map Complex.re)).PosSemidef :=
    re_effect_complement (firstTransposeComplex F) ▸ re_posSemidef hΓc
  obtain ⟨G, hG, hGc, hlt⟩ := twoTwo_real_ppt_strict a d b hd ha hb hMixed (F.map Complex.re)
    (re_posSemidef hF) hF'c (re_posSemidef hΓ) hΓ'c
  refine ⟨G.map Complex.ofReal, ofReal_posSemidef hG,
    ofReal_effect_complement G ▸ ofReal_posSemidef hGc, ?_⟩
  rw [trace_re_real_right, trace_re_real_right]
  simpa only [Matrix.map_map, Function.comp_def, Complex.ofReal_re, Matrix.map_id'] using hlt

private theorem localCompression_firstTranspose {n₁ n₂ m₁ m₂ : Type}
    [Fintype n₁] [Fintype n₂] (X : Matrix n₁ m₁ ℝ) (Y : Matrix n₂ m₂ ℝ)
    (F : Matrix (n₁ × n₂) (n₁ × n₂) ℝ) :
    firstTranspose ((X ⊗ₖ Y)ᵀ * F * (X ⊗ₖ Y)) =
      (X ⊗ₖ Y)ᵀ * firstTranspose F * (X ⊗ₖ Y) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  let M (a c : n₁) (b d : n₂) :=
    (X c i * Y d j * F (a,d) (c,b)) * (X a k * Y b l)
  simp only [firstTranspose, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
  change (∑ a, ∑ b, ∑ c, ∑ d,
    (X c k * Y d j * F (c,d) (a,b)) * (X a i * Y b l)) = ∑ a, ∑ b, ∑ c, ∑ d, M a c b d
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ d, M c a b d := by
      congr with a
      congr with b
      congr with c
      congr with d
      dsimp [M]
      ring
    _ = ∑ a, ∑ c, ∑ b, ∑ d, M c a b d :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, ∑ d, M c a b d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private theorem improve_effect_on_reducing_block {n m : Type} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (W : Matrix n m ℝ)
    (D F : Matrix n n ℝ) (C G : Matrix m m ℝ) (hIso : Wᵀ * W = 1)
    (hD : D.IsSymm) (hC : C.IsSymm) (hReduce : D * W = W * C)
    (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef) (hG : G.PosSemidef)
    (hGc : (1 - G).PosSemidef)
    (hImprove : ((Wᵀ * F * W) * C).trace < (G * C).trace) :
    ∃ F' : Matrix n n ℝ, F'.PosSemidef ∧ (1 - F').PosSemidef ∧
      (F * D).trace < (F' * D).trace := by
  let P := W * Wᵀ
  let Q := 1 - P
  let F' := W * G * Wᵀ + Q * F * Q
  have hP : P * P = P := by
    change (W * Wᵀ) * (W * Wᵀ) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᵀ, hIso, Matrix.one_mul]
  have hQ : Q * Q = Q := by dsimp [Q]; noncomm_ring [hP]
  have hQt : Qᵀ = Q := by simp [Q, P, Matrix.transpose_mul]
  have hReduce' : Wᵀ * D = C * Wᵀ := by
    simpa only [Matrix.transpose_mul, hD.eq, hC.eq] using congrArg Matrix.transpose hReduce
  have hPD : P * D = D * P := by
    dsimp [P]
    rw [Matrix.mul_assoc W Wᵀ D, hReduce', ← Matrix.mul_assoc W C Wᵀ,
      ← Matrix.mul_assoc D W Wᵀ, hReduce]
  have hComp : Wᵀ * D * W = C := by
    rw [Matrix.mul_assoc, hReduce, ← Matrix.mul_assoc, hIso, Matrix.one_mul]
  have hDecomp : D = P * D * P + Q * D * Q := by
    dsimp [Q]
    rw [hPD]
    noncomm_ring [hP, hPD]
  refine ⟨F', ?_, ?_, ?_⟩
  · have hG' : (W * G * Wᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        hG.conjTranspose_mul_mul_same Wᵀ
    have hF' : (Q * F * Q).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] using
        hF.conjTranspose_mul_mul_same Q
    exact hG'.add hF'
  · have he : 1 - F' = W * (1 - G) * Wᵀ + Q * (1 - F) * Q := by
      simp only [F', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hQ]
      change 1 - (W * G * Wᵀ + Q * F * Q) = P - W * G * Wᵀ + (Q - Q * F * Q)
      dsimp [Q]
      abel
    rw [he]
    have hG' : (W * (1 - G) * Wᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        hGc.conjTranspose_mul_mul_same Wᵀ
    have hF' : (Q * (1 - F) * Q).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hQt] using
        hFc.conjTranspose_mul_mul_same Q
    exact hG'.add hF'
  · have hTrace (L : Matrix n n ℝ) (V : Matrix m m ℝ) :
        (L * (W * V * Wᵀ)).trace = ((Wᵀ * L * W) * V).trace := by
      rw [Matrix.trace_mul_cycle' L (W * V) Wᵀ, ← Matrix.mul_assoc L W V,
        ← Matrix.mul_assoc Wᵀ (L * W) V, ← Matrix.mul_assoc Wᵀ L W]
    have hTrace' : (W * G * Wᵀ * D).trace = (G * C).trace := by
      rw [Matrix.trace_mul_comm, hTrace, hComp, Matrix.trace_mul_comm]
    have hBlock : P * D * P = W * C * Wᵀ := by
      calc
        P * D * P = W * (Wᵀ * D * W) * Wᵀ := by simp only [P, Matrix.mul_assoc]
        _ = _ := by rw [hComp]
    have hRemain : (F * (Q * D * Q)).trace = (Q * F * Q * D).trace := by
      rw [Matrix.trace_mul_cycle' F (Q * D) Q, ← Matrix.mul_assoc F Q D,
        ← Matrix.mul_assoc Q (F * Q) D, ← Matrix.mul_assoc Q F Q]
    have hOriginal : (F * D).trace = ((Wᵀ * F * W) * C).trace + (Q * F * Q * D).trace := by
      conv_lhs => rw [hDecomp]
      rw [Matrix.mul_add, Matrix.trace_add, hBlock, hTrace, hRemain]
    have hNew : (F' * D).trace = (G * C).trace + (Q * F * Q * D).trace := by
      change ((W * G * Wᵀ + Q * F * Q) * D).trace = _
      rw [Matrix.add_mul, Matrix.trace_add, hTrace']
    rw [hOriginal, hNew]
    linarith only [hImprove]

private theorem twoTwoFullDifference_isSymm (a d b : ℝ) : (twoTwoFullDifference a d b).IsSymm := by
  have hq (t : ℝ) : (activeQubit a d t).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.IsSymm, twoTwoFullDifference, Matrix.transpose_sub, ← Matrix.kroneckerMap_transpose,
    (hq b).eq, (hq (-b)).eq]

private theorem twoTwoDifference_isSymm (a d b : ℝ) : (twoTwoDifference a d b).IsSymm := by
  have hq (t : ℝ) : (symmetricPair (Real.sqrt 2) a d t).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.IsSymm, twoTwoDifference, Matrix.transpose_sub, ← Matrix.kroneckerMap_transpose,
    (hq b).eq, (hq (-b)).eq]

private theorem twoTwoFull_real_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ)
    (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hΓ : (firstTranspose F).PosSemidef) (hΓc : (1 - firstTranspose F).PosSemidef) :
    ∃ G, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * twoTwoFullDifference a d b).trace < (G * twoTwoFullDifference a d b).trace := by
  let W := twoTwoDickeEmbedding
  let E := Wᵀ * F * W
  have hIso : Wᵀ * W = 1 := twoTwoDickeEmbedding_columns
  have hΓE : firstTranspose E = Wᵀ * firstTranspose F * W :=
    localCompression_firstTranspose _ _ _
  have hp (T : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ) (ht : T.PosSemidef) : (Wᵀ * T * W).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ht.conjTranspose_mul_mul_same W
  have hComp (T : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℝ) : Wᵀ * (1 - T) * W = 1 - Wᵀ * T * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hIso]
  have hE : E.PosSemidef := hp F hF
  have hEc : (1 - E).PosSemidef := hComp F ▸ hp _ hFc
  have hEΓ : (firstTranspose E).PosSemidef := hΓE.symm ▸ hp _ hΓ
  have hEΓc : (1 - firstTranspose E).PosSemidef := by
    rw [hΓE, ← hComp]
    exact hp _ hΓc
  obtain ⟨G, hG, hGc, hImprove⟩ := twoTwo_real_ppt_strict a d b hd ha hb hMixed E hE hEc hEΓ hEΓc
  exact improve_effect_on_reducing_block W (twoTwoFullDifference a d b) F (twoTwoDifference a d b) G
    hIso (twoTwoFullDifference_isSymm a d b) (twoTwoDifference_isSymm a d b)
    (twoTwoDifference_intertwines a d b) hF hFc hG hGc hImprove

/-- No complex PPT effect attains the unrestricted optimum on the full balanced
four-copy active problem. The witness is an unrestricted binary effect. -/
theorem twoTwoFull_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) (hF : F.PosSemidef)
    (hFc : (1 - F).PosSemidef) (hΓ : (firstTransposeComplex F).PosSemidef)
    (hΓc : (1 - firstTransposeComplex F).PosSemidef) :
    let D := (twoTwoFullDifference a d b).map Complex.ofReal
    ∃ G : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * D).trace.re < (G * D).trace.re := by
  have hF'c : (1 - F.map Complex.re).PosSemidef := re_effect_complement F ▸ re_posSemidef hFc
  have hΓ'c : (1 - firstTranspose (F.map Complex.re)).PosSemidef :=
    re_effect_complement (firstTransposeComplex F) ▸ re_posSemidef hΓc
  obtain ⟨G, hG, hGc, hlt⟩ := twoTwoFull_real_ppt_strict a d b hd ha hb hMixed (F.map Complex.re)
    (re_posSemidef hF) hF'c (re_posSemidef hΓ) hΓ'c
  refine ⟨G.map Complex.ofReal, ofReal_posSemidef hG,
    ofReal_effect_complement G ▸ ofReal_posSemidef hGc, ?_⟩
  rw [trace_re_real_right, trace_re_real_right]
  simpa only [Matrix.map_map, Function.comp_def, Complex.ofReal_re, Matrix.map_id'] using hlt

/-- The difference of the two active Wu four-copy hypotheses in the (2|2) grouping. -/
def twoTwoWuDifference (x z : ℝ) :
    Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
  let pair (t : ℝ) :=
    WuGibbsThreeCopyDiscrimination.qubit t z ⊗ₖ WuGibbsThreeCopyDiscrimination.qubit t z
  pair x ⊗ₖ pair x - pair (-x) ⊗ₖ pair (-x)

private theorem twoTwoFullDifference_Wu (x z : ℝ) :
    (twoTwoFullDifference ((1 + z) / 2) ((1 - z) / 2) (x / 2)).map Complex.ofReal =
      twoTwoWuDifference x z := by
  ext i j
  simp only [twoTwoFullDifference, twoTwoWuDifference, Matrix.map_apply,
    Matrix.sub_apply, Matrix.kroneckerMap_apply, Complex.ofReal_sub, Complex.ofReal_mul,
    ← activeQubit_Wu, Matrix.map_apply, neg_div]

/-- In normalized Wu coordinates, every balanced-cut PPT binary effect has
strictly smaller payoff than an unrestricted effect on the four active copies. -/
theorem twoTwoWu_ppt_strict (x z : ℝ) (hx : 0 < x) (hz : 0 < z) (hMixed : x^2+z^2 < 1)
    (F : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ)
    (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hΓ : (firstTransposeComplex F).PosSemidef) (hΓc : (1 - firstTransposeComplex F).PosSemidef) :
    ∃ G, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * twoTwoWuDifference x z).trace.re < (G * twoTwoWuDifference x z).trace.re := by
  have hz₁ : z < 1 := by nlinarith [sq_nonneg x, sq_nonneg (z-1)]
  have hd : 0 < (1 - z) / 2 := by linarith
  have ha : (1 - z) / 2 < (1 + z) / 2 := by linarith
  have hb : 0 < x / 2 := by linarith
  have hp : (x / 2)^2 < ((1 + z) / 2) * ((1 - z) / 2) := by nlinarith
  simpa only [twoTwoFullDifference_Wu] using
    twoTwoFull_ppt_strict ((1 + z) / 2) ((1 - z) / 2) (x / 2) hd ha hb hp F hF hFc hΓ hΓc

#print axioms polarFrame_obstruction
#print axioms oneThreeSign_not_fixed
#print axioms twoTwoSign_not_fixed
#print axioms twoTwo_supportedSign_not_fixed
#print axioms spinTwoBlock_polar_exists
#print axioms twoTwo_real_ppt_strict
#print axioms twoTwo_ppt_strict
#print axioms twoTwoFull_ppt_strict
#print axioms twoTwoWu_ppt_strict

end D5.S3.Quantum.Measurement.WuGibbsFourCopyPPT
