import D5.S3.Quantum.Measurement.WuGibbsFourCopyPPT

/-! Strict PPT separation for four active Wu copies across the first-qubit cut. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option Elab.async false

noncomputable section

namespace D5.S3.Quantum.Measurement.WuGibbsFourCopyUnbalanced

open _root_.Matrix
open scoped _root_.Matrix MatrixOrder ComplexOrder Kronecker
open WuGibbsFourCopyPPT

open private oneThreeEven oneThreeOdd oneThreeAlt oneThreeCandidate coupledSign spinOneSign
  activeQubit symmetricTriple spinTwoTable sqrtTwo_mul_sqrtThree firstTranspose_trace
  chiralPair chiralPair_split effect_saturates_frames chiral_frames_gram frame_projection
  balanced_weight_column blockDiag_posDef polar_orientation
  re_posSemidef ofReal_posSemidef re_effect_complement ofReal_effect_complement trace_re_real_right
  tripleDicke oneThreeDickeEmbedding_columns oneThreeDifference_intertwines
  localCompression_firstTranspose improve_effect_on_reducing_block
  from D5.S3.Quantum.Measurement.WuGibbsFourCopyPPT

open private qubit_state from D5.S3.Quantum.Measurement.WuGibbsThreeCopyDiscrimination

private abbrev Block := Fin 2 × Fin 4
private abbrev Copies := Fin 2 × WuGibbsThreeCopyDiscrimination.Qubits

set_option maxHeartbeats 3500000 in
-- Expand the density difference in the two coupled nonzero spin sectors.
private theorem oneThree_sectors (r s a d b : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    activeQubit a d b ⊗ₖ symmetricTriple s a d b -
        activeQubit a d (-b) ⊗ₖ symmetricTriple s a d (-b) =
      coupledSign (oneThreeEven r) (oneThreeOdd s) (oneThreeAlt r s)
        (2 * r * b * (a * d - b ^ 2) * a) (2 * r * b * (a * d - b ^ 2) * d)
        (spinTwoTable (r*s) a d b) := by
  have hr3 : r ^ 3 = 2 * r := by linear_combination r * hr
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [activeQubit, symmetricTriple, coupledSign, oneThreeEven, oneThreeOdd, oneThreeAlt,
      spinOneSign, spinTwoTable, Matrix.kroneckerMap_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      finProdFinEquiv, smul_eq_mul] <;>
    ring_nf <;> norm_num [hr, hr3, hs] <;> ring

set_option maxHeartbeats 2800000 in
-- Check the six Gram blocks of the even, odd and alternating columns.
private theorem oneThree_gram (r s : ℝ) (hr : r ^ 2 = 2) (hs : s ^ 2 = 3) :
    let E := oneThreeEven r
    let O := oneThreeOdd s
    let A := oneThreeAlt r s
    Eᵀ * E = 1 ∧ Oᵀ * O = 1 ∧ Aᵀ * A = 1 ∧
      Eᵀ * O = 0 ∧ Eᵀ * A = 0 ∧ Oᵀ * A = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j
     fin_cases i <;> fin_cases j <;>
       norm_num [oneThreeEven, oneThreeOdd, oneThreeAlt, Matrix.mul_apply, Matrix.transpose_apply,
         Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, finProdFinEquiv] <;>
       ring_nf <;> norm_num [hr, hs])

private theorem coupled_certificate (a d b : ℝ) (hd : 0 < d) (hb : 0 < b)
    (hMixed : b ^ 2 < a * d) (U : Matrix (Fin 3) (Fin 2) ℝ) (hU : Uᵀ * U = 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) (hB : spinTwoBlock a d b = U * H) :
    let E := oneThreeEven (Real.sqrt 2)
    let O := oneThreeOdd (Real.sqrt 3)
    let A := oneThreeAlt (Real.sqrt 2) (Real.sqrt 3)
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    let X := Matrix.fromCols (E * U) (A * J)
    let Y := Matrix.fromCols O (A * W)
    let k := 2 * Real.sqrt 2 * b * (a * d - b ^ 2) * spinOneLength a d
    let K := Matrix.fromBlocks H 0 0 ((k • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    Xᵀ * X = 1 ∧ Yᵀ * Y = 1 ∧ Xᵀ * Y = 0 ∧ K.PosDef ∧
      oneThreeDifference a d b = chiralPair X Y K := by
  dsimp only
  let r := Real.sqrt (2 : ℝ)
  let s := Real.sqrt (3 : ℝ)
  let h := spinOneLength a d
  let k := 2 * r * b * (a*d-b^2) * h
  let E := oneThreeEven r
  let O := oneThreeOdd s
  let A := oneThreeAlt r s
  let J : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
  let W : Matrix (Fin 3) (Fin 1) ℝ := !![a/h; 0; d/h]
  let X := Matrix.fromCols (E * U) (A * J)
  let Y := Matrix.fromCols O (A * W)
  let K₁ := k • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let K := Matrix.fromBlocks H 0 0 K₁
  change Xᵀ * X = 1 ∧ Yᵀ * Y = 1 ∧ Xᵀ * Y = 0 ∧ K.PosDef ∧
    oneThreeDifference a d b = chiralPair X Y K
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hE, hO, hA, hEO, hEA, hOA⟩ := oneThree_gram r s hr hs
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
        field_simp [hh.ne']
    have hactual := oneThree_sectors r s a d b hr hs
    change oneThreeDifference a d b = coupledSign E O A _ _ (spinTwoTable (r*s) a d b) at hactual
    have ht : r * s = Real.sqrt 6 := sqrtTwo_mul_sqrtThree
    rw [ht, show spinTwoTable (Real.sqrt 6) a d b = spinTwoBlock a d b from rfl, hB] at hactual
    rw [hactual]
    simp only [chiralPair, X, Y, K, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add, add_zero,
      coupledSign, Matrix.transpose_add, Matrix.transpose_mul]
    rw [← hsmall]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
    abel

private theorem transpose_product_zero {n m k : Type} [Fintype n]
    (X : Matrix n m ℝ) (Y : Matrix n k ℝ) (h : Xᵀ * Y = 0) : Yᵀ * X = 0 := by
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
    congrArg Matrix.transpose h

private theorem joined_gram {n m k : Type} [Fintype n] [DecidableEq m] [DecidableEq k]
    (X : Matrix n m ℝ) (Y : Matrix n k ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (hXY : Xᵀ * Y = 0) :
    (Matrix.fromCols X Y)ᵀ * Matrix.fromCols X Y = 1 := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hX, hY, hXY,
    transpose_product_zero X Y hXY, Matrix.fromBlocks_one]

private def evenKernelCoords (a d : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![Real.sqrt 2 * Real.sqrt 3 * d ^ 2; -2 * a * d; Real.sqrt 2 * Real.sqrt 3 * a ^ 2]

private def oddKernelCoords (a d : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![d; 0; -a]

private theorem polarNormal_gram (a d : ℝ) (hd : 0 < d)
    (U : Matrix (Fin 3) (Fin 2) ℝ) (hU : Uᵀ * U = 1)
    (hOrientation : (fun i => U i 1) =
      ((normalLength a d)⁻¹ • polarNormal a d) ⨯₃ (fun i => U i 0)) :
    let V := (normalLength a d)⁻¹ • evenKernelCoords a d
    Vᵀ * V = 1 ∧ Uᵀ * V = 0 := by
  let L := normalLength a d
  let p := polarNormal a d
  let n := L⁻¹ • p
  let w : Fin 3 → ℝ := fun i => U i 0
  let v : Fin 3 → ℝ := fun i => U i 1
  let V := L⁻¹ • evenKernelCoords a d
  change Vᵀ * V = 1 ∧ Uᵀ * V = 0
  have hL : 0 < L := Real.sqrt_pos.2 (by change 0 < 6*a^4+4*a^2*d^2+6*d^4; positivity)
  have hp : p ⬝ᵥ p = L ^ 2 := by
    unfold p L normalLength polarNormal
    rw [Real.sq_sqrt (by positivity), Matrix.vec3_dotProduct]
    have ht : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring_nf
    simp only [ht]
    ring
  have hn : n ⬝ᵥ n = 1 := by
    rw [show n = L⁻¹ • p from rfl, smul_dotProduct, dotProduct_smul, hp]
    simp only [smul_eq_mul]
    field_simp [hL.ne']
  have hw : w ⬝ᵥ w = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, w, dotProduct] using
      congrFun (congrFun hU 0) 0
  have hv : v ⬝ᵥ v = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, v, dotProduct] using
      congrFun (congrFun hU 1) 1
  change v = n ⨯₃ w at hOrientation
  have hwn : w ⬝ᵥ n = 0 := by
    have h := cross_dot_cross n w n w
    rw [← hOrientation, hv, hn, hw, dotProduct_comm n w] at h
    exact mul_self_eq_zero.mp (by nlinarith only [h])
  have hvn : v ⬝ᵥ n = 0 := by rw [hOrientation, dotProduct_comm, dot_self_cross]
  have hV : (fun i => V i 0) = n := by
    funext i
    fin_cases i <;>
      norm_num [V, n, p, evenKernelCoords, polarNormal, sqrtTwo_mul_sqrtThree, Matrix.smul_apply]
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    change (fun i => V i 0) ⬝ᵥ (fun i => V i 0) = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    rw [hV, hn, Matrix.one_apply_eq]
  · ext i j
    fin_cases i <;> fin_cases j
    · change w ⬝ᵥ (fun i => V i 0) = 0
      rw [hV, hwn]
    · change v ⬝ᵥ (fun i => V i 0) = 0
      rw [hV, hvn]

private theorem spinOneKernel_gram (a d : ℝ) (hd : 0 < d) :
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    let Z := (spinOneLength a d)⁻¹ • oddKernelCoords a d
    Zᵀ * Z = 1 ∧ Jᵀ * Z = 0 ∧ Wᵀ * Z = 0 := by
  have hh : 0 < spinOneLength a d := Real.sqrt_pos.2 (by positivity)
  have hs : spinOneLength a d ^ 2 = a ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i
    fin_cases j
    norm_num [oddKernelCoords, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  all_goals field_simp [hh.ne']
  all_goals nlinarith only [hs]

private def evenKernel (a d : ℝ) : Matrix Block (Fin 1) ℝ :=
  oneThreeEven (Real.sqrt 2) * evenKernelCoords a d

private def oddKernel (a d : ℝ) : Matrix Block (Fin 1) ℝ :=
  oneThreeAlt (Real.sqrt 2) (Real.sqrt 3) * oddKernelCoords a d

private theorem kernel_completes_support (a d : ℝ) (hd : 0 < d)
    (U : Matrix (Fin 3) (Fin 2) ℝ) (hU : Uᵀ * U = 1)
    (hOrientation : (fun i => U i 1) =
      ((normalLength a d)⁻¹ • polarNormal a d) ⨯₃ (fun i => U i 0)) :
    let E := oneThreeEven (Real.sqrt 2)
    let O := oneThreeOdd (Real.sqrt 3)
    let T := oneThreeAlt (Real.sqrt 2) (Real.sqrt 3)
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    let X := Matrix.fromCols (E * U) (T * J)
    let Y := Matrix.fromCols O (T * W)
    let N := Matrix.fromCols ((normalLength a d)⁻¹ • evenKernel a d)
      ((spinOneLength a d)⁻¹ • oddKernel a d)
    Xᵀ * X = 1 → Yᵀ * Y = 1 → Xᵀ * Y = 0 →
    X * Xᵀ + Y * Yᵀ + N * Nᵀ = 1 := by
  dsimp only
  intro hX hY hXY
  let r := Real.sqrt (2 : ℝ)
  let s := Real.sqrt (3 : ℝ)
  let E := oneThreeEven r
  let O := oneThreeOdd s
  let T := oneThreeAlt r s
  let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
  let W : Matrix (Fin 3) (Fin 1) ℝ := !![a / spinOneLength a d; 0; d / spinOneLength a d]
  let V := (normalLength a d)⁻¹ • evenKernelCoords a d
  let Z := (spinOneLength a d)⁻¹ • oddKernelCoords a d
  let X := Matrix.fromCols (E * U) (T * J)
  let Y := Matrix.fromCols O (T * W)
  let N := Matrix.fromCols (E * V) (T * Z)
  change Xᵀ * X = 1 at hX
  change Yᵀ * Y = 1 at hY
  change Xᵀ * Y = 0 at hXY
  obtain ⟨hE, hO, hT, hEO, hET, hOT⟩ := oneThree_gram r s
    (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))
  change Eᵀ * E = 1 at hE
  change Oᵀ * O = 1 at hO
  change Tᵀ * T = 1 at hT
  change Eᵀ * O = 0 at hEO
  change Eᵀ * T = 0 at hET
  change Oᵀ * T = 0 at hOT
  have hTE := transpose_product_zero E T hET
  have hOE := transpose_product_zero E O hEO
  have hV : Vᵀ * V = 1 ∧ Uᵀ * V = 0 := polarNormal_gram a d hd U hU hOrientation
  have hZ : Zᵀ * Z = 1 ∧ Jᵀ * Z = 0 ∧ Wᵀ * Z = 0 := spinOneKernel_gram a d hd
  have hNV : Nᵀ * N = 1 := by
    apply joined_gram
    · simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE,
        Matrix.one_mul, hV.1]
    · simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, hT,
        Matrix.one_mul, hZ.1]
    · simp only [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hET,
        Matrix.zero_mul, Matrix.mul_zero]
  have hXN : Xᵀ * N = 0 := by
    simp only [X, N, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, ← Matrix.mul_assoc Tᵀ, hE, hT, hET, hTE,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, hV.2, hZ.2.1, Matrix.fromBlocks_zero]
  have hYN : Yᵀ * N = 0 := by
    simp only [Y, N, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, ← Matrix.mul_assoc Oᵀ, hT, hTE, hOE, hOT,
      Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, hZ.2.2, Matrix.fromBlocks_zero]
  let B := Matrix.fromCols (Matrix.fromCols X Y) N
  have hB : Bᵀ * B = 1 := by
    apply joined_gram _ _ (joined_gram X Y hX hY hXY) hNV
    simp only [Matrix.transpose_fromCols, Matrix.fromRows_mul, hXN, hYN, Matrix.fromRows_zero]
  have hCard : Fintype.card (((Fin 2 ⊕ Fin 1) ⊕ (Fin 2 ⊕ Fin 1)) ⊕ (Fin 1 ⊕ Fin 1)) =
      Fintype.card Block := by decide
  have hFull : B * Bᵀ = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ hCard).mp hB
  change X * Xᵀ + Y * Yᵀ +
    Matrix.fromCols ((normalLength a d)⁻¹ • evenKernel a d)
      ((spinOneLength a d)⁻¹ • oddKernel a d) *
      (Matrix.fromCols ((normalLength a d)⁻¹ • evenKernel a d)
      ((spinOneLength a d)⁻¹ • oddKernel a d))ᵀ = 1
  simpa only [B, N, E, T, V, Z, evenKernel, oddKernel, r, s, Matrix.mul_smul,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] using hFull

private def chiralPart (S : Matrix Block Block ℝ) : Matrix Block Block ℝ :=
  Matrix.of fun i j =>
    if (i.1.val + i.2.val + j.1.val + j.2.val) % 2 = 0 then 0 else S i j

private theorem firstTranspose_chiralPart (S : Matrix Block Block ℝ) :
    firstTranspose (chiralPart S) = chiralPart (firstTranspose S) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have h : k.val + j.val + i.val + l.val = i.val + j.val + k.val + l.val := by ac_rfl
  simp only [firstTranspose, chiralPart, Matrix.of_apply, h]

private def kernelCross (a d : ℝ) : Matrix Block Block ℝ :=
  evenKernel a d * (oddKernel a d)ᵀ + oddKernel a d * (evenKernel a d)ᵀ

set_option maxHeartbeats 2400000 in
-- Check the kernel correction entrywise under the product-basis partial transpose.
private theorem kernelCross_fixed (a d : ℝ) :
    firstTranspose (kernelCross a d) = kernelCross a d := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [firstTranspose, kernelCross, evenKernel, oddKernel, evenKernelCoords,
      oddKernelCoords, oneThreeEven, oneThreeAlt, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ, finProdFinEquiv] <;> ring

set_option maxHeartbeats 3500000 in
-- Check the parity mask on the support sign and all three symmetric kernel terms.
private theorem chiralPart_with_kernel (a d c e α : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    chiralPart (oneThreeSign a d 0 U + c • (evenKernel a d * (evenKernel a d)ᵀ) +
      e • (oddKernel a d * (oddKernel a d)ᵀ) + α • kernelCross a d) =
    oneThreeSign a d 0 U + α • kernelCross a d := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [chiralPart, oneThreeSign, oneThreeCandidate, coupledSign, spinOneSign,
      kernelCross, evenKernel, oddKernel, evenKernelCoords, oddKernelCoords, oneThreeEven,
      oneThreeOdd, oneThreeAlt, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Fin.sum_univ_succ, finProdFinEquiv, smul_eq_mul]

private theorem support_sign_action {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]
    (X Y : Matrix n m ℝ) (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (hXY : Xᵀ * Y = 0) :
    let S := chiralPair X Y 1
    S.IsSymm ∧ S * X = Y ∧ S * Y = X := by
  have hYX := transpose_product_zero X Y hXY
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold Matrix.IsSymm chiralPair
    rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  all_goals
    simp only [chiralPair, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.add_mul, Matrix.mul_assoc, hX, hY, hXY, hYX, Matrix.mul_zero, zero_add, add_zero]

private theorem support_sign_formula (a d : ℝ) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    let E := oneThreeEven (Real.sqrt 2)
    let O := oneThreeOdd (Real.sqrt 3)
    let T := oneThreeAlt (Real.sqrt 2) (Real.sqrt 3)
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    chiralPair (Matrix.fromCols (E * U) (T * J)) (Matrix.fromCols O (T * W)) 1 =
      oneThreeSign a d 0 U := by
  dsimp only
  let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
  let W : Matrix (Fin 3) (Fin 1) ℝ := !![a / spinOneLength a d; 0; d / spinOneLength a d]
  have hw : J * Wᵀ + (J * Wᵀ)ᵀ = spinOneSign (a / spinOneLength a d) (d / spinOneLength a d) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, W, spinOneSign, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
        Matrix.vecMul, dotProduct, Matrix.head_cons, Matrix.tail_cons]
  have hz : (Matrix.of (fun (_ _ : Block) => (0 : ℝ))) = 0 := rfl
  simp only [chiralPair, Matrix.mul_one, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
    oneThreeSign, oneThreeCandidate, zero_mul, hz, add_zero, coupledSign]
  rw [← hw]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]
  abel

private theorem kernel_residual_form (a d : ℝ) (R : Matrix Block Block ℝ) (hR : R.IsSymm)
    (N : Matrix Block (Fin 1 ⊕ Fin 1) ℝ)
    (hN : N = Matrix.fromCols ((normalLength a d)⁻¹ • evenKernel a d)
      ((spinOneLength a d)⁻¹ • oddKernel a d))
    (hResid : R = N * (Nᵀ * R * N) * Nᵀ) :
    ∃ c e α : ℝ, R = c • (evenKernel a d * (evenKernel a d)ᵀ) +
      e • (oddKernel a d * (oddKernel a d)ᵀ) + α • kernelCross a d := by
  let C := Nᵀ * R * N
  have hC : C.IsSymm := by
    change (Nᵀ * R * N)ᵀ = Nᵀ * R * N
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq, Matrix.mul_assoc]
  let l := (normalLength a d)⁻¹
  let h := (spinOneLength a d)⁻¹
  let i₀ : Fin 1 ⊕ Fin 1 := Sum.inl 0
  let i₁ : Fin 1 ⊕ Fin 1 := Sum.inr 0
  have hCeq : C (Sum.inr 0) (Sum.inl 0) = C (Sum.inl 0) (Sum.inr 0) := hC.apply i₀ i₁
  refine ⟨l*l*C i₀ i₀, h*h*C i₁ i₁, l*h*C i₀ i₁, ?_⟩
  calc
    R = N * C * Nᵀ := hResid
    _ = _ := by
      ext i j
      simp only [hN, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Fin.sum_univ_one, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kernelCross]
      rw [hCeq]
      dsimp only [i₀, i₁, l, h]
      ring

private theorem saturatedSign_not_fixed (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (U : Matrix (Fin 3) (Fin 2) ℝ) (hU : Uᵀ * U = 1)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef)
    (hPolar : spinTwoBlock a d b = U * H) (S : Matrix Block Block ℝ) (hS : S.IsSymm) :
    let E := oneThreeEven (Real.sqrt 2)
    let O := oneThreeOdd (Real.sqrt 3)
    let T := oneThreeAlt (Real.sqrt 2) (Real.sqrt 3)
    let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
    let W : Matrix (Fin 3) (Fin 1) ℝ :=
      !![a / spinOneLength a d; 0; d / spinOneLength a d]
    let X := Matrix.fromCols (E * U) (T * J)
    let Y := Matrix.fromCols O (T * W)
    Xᵀ * X = 1 → Yᵀ * Y = 1 → Xᵀ * Y = 0 →
    S * X = Y → S * Y = X → firstTranspose S ≠ S := by
  dsimp only
  intro hX hY hXY hSX hSY hFixed
  let E := oneThreeEven (Real.sqrt 2)
  let O := oneThreeOdd (Real.sqrt 3)
  let T := oneThreeAlt (Real.sqrt 2) (Real.sqrt 3)
  let J : Matrix (Fin 3) (Fin 1) ℝ := !![0;1;0]
  let W : Matrix (Fin 3) (Fin 1) ℝ :=
    !![a / spinOneLength a d; 0; d / spinOneLength a d]
  let X := Matrix.fromCols (E * U) (T * J)
  let Y := Matrix.fromCols O (T * W)
  let N := Matrix.fromCols ((normalLength a d)⁻¹ • evenKernel a d)
    ((spinOneLength a d)⁻¹ • oddKernel a d)
  let S₀ := chiralPair X Y 1
  let R := S - S₀
  have h₀ : S₀.IsSymm ∧ S₀ * X = Y ∧ S₀ * Y = X := support_sign_action X Y hX hY hXY
  have hSign : S₀ = oneThreeSign a d 0 U := support_sign_formula a d U
  have hR : R.IsSymm := by
    change (S - S₀)ᵀ = S - S₀
    rw [Matrix.transpose_sub, hS.eq, h₀.1.eq]
  have hRX : R * X = 0 := by
    rw [show R = S - S₀ from rfl, Matrix.sub_mul, hSX, h₀.2.1, sub_self]
  have hRY : R * Y = 0 := by
    rw [show R = S - S₀ from rfl, Matrix.sub_mul, hSY, h₀.2.2, sub_self]
  have hOrientation := polar_orientation a d b hd ha hb hMixed U hU H hH.det_pos hPolar
  have hFull : X * Xᵀ + Y * Yᵀ + N * Nᵀ = 1 :=
    kernel_completes_support a d hd U hU hOrientation hX hY hXY
  have hRight : R * (N * Nᵀ) = R := by
    have he := congrArg (fun M => R * M) hFull
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc R X Xᵀ, ← Matrix.mul_assoc R Y Yᵀ,
      hRX, hRY, Matrix.zero_mul, zero_add, Matrix.mul_one] using he
  have hLeft : (N * Nᵀ) * R = R := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq] using
      congrArg Matrix.transpose hRight
  have hResid : R = N * (Nᵀ * R * N) * Nᵀ := by
    calc
      R = (N * Nᵀ) * R * (N * Nᵀ) := by rw [hLeft, hRight]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨c, e, α, hForm⟩ := kernel_residual_form a d R hR N rfl hResid
  have hSForm : S = oneThreeSign a d 0 U + c • (evenKernel a d * (evenKernel a d)ᵀ) +
      e • (oddKernel a d * (oddKernel a d)ᵀ) + α • kernelCross a d := by
    rw [← hSign]
    calc
      S = S₀ + R := by dsimp only [R]; abel
      _ = _ := by rw [hForm]; abel
  have hChiral : chiralPart S = oneThreeSign a d 0 U + α • kernelCross a d := by
    rw [hSForm]
    exact chiralPart_with_kernel a d c e α U
  have hChiralFixed : firstTranspose (chiralPart S) = chiralPart S := by
    rw [firstTranspose_chiralPart, hFixed]
  rw [hChiral] at hChiralFixed
  have hEntry (i j : Block) := congrFun (congrFun hChiralFixed i) j
  have hCross (i j : Block) := congrFun (congrFun (kernelCross_fixed a d) i) j
  apply oneThreeSign_not_fixed a d b 0 hd ha hb hMixed U hU H hH.det_pos hPolar
  ext i j
  have he := hEntry i j
  have hc := hCross i j
  change kernelCross a d (j.1, i.2) (i.1, j.2) = kernelCross a d i j at hc
  simp only [firstTranspose, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, hc] at he ⊢
  exact add_right_cancel he

private theorem oneThree_real_fixed_effect_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix (Block) (Block) ℝ) (hF : F.PosSemidef)
    (hFc : (1 - F).PosSemidef)
      (hΓ : firstTranspose F = F) :
    ∃ G : Matrix (Block) (Block) ℝ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * oneThreeDifference a d b).trace < (G * oneThreeDifference a d b).trace := by
  obtain ⟨U, H, hU, hH, hB⟩ := spinTwoBlock_polar_exists a d b hd ha hb hMixed
  let E := oneThreeEven (Real.sqrt 2)
  let O := oneThreeOdd (Real.sqrt 3)
  let T := oneThreeAlt (Real.sqrt 2) (Real.sqrt 3)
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
      oneThreeDifference a d b = chiralPair X Y K :=
    coupled_certificate a d b hd hb hMixed U hU H hH hB
  obtain ⟨hX, hY, hXY, hK, hD⟩ := hc
  have hKsym : K.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hK.isHermitian.eq
  have hPQD : oneThreeDifference a d b = P * K * Pᴴ - Q * K * Qᴴ :=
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
    simp [S, Matrix.sub_mul, Matrix.add_mul, hFP, two_smul]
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
  have hΓS : firstTranspose S = S := by
    ext i j
    have e := congrFun (congrFun hΓ i) j
    change F (j.1, i.2) (i.1, j.2) = F i j at e
    simp only [S, firstTranspose, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
      e, Matrix.one_apply, Prod.mk.injEq]
    rcases i with ⟨i₁, i₂⟩
    rcases j with ⟨j₁, j₂⟩
    simp [eq_comm (a := j₁) (b := i₁)]
  exact saturatedSign_not_fixed a d b hd ha hb hMixed U hU H hH hB S hSymm
    hX hY hXY hSX hSY hΓS

private theorem activeQubit_isSymm (a d b : ℝ) : (activeQubit a d b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem oneThreeDifference_isSymm (a d b : ℝ) : (oneThreeDifference a d b).IsSymm := by
  have hq (t : ℝ) : (symmetricTriple (Real.sqrt 3) a d t).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [Matrix.IsSymm, oneThreeDifference, Matrix.transpose_sub,
    ← Matrix.kroneckerMap_transpose, (activeQubit_isSymm a d b).eq,
    (activeQubit_isSymm a d (-b)).eq, (hq b).eq, (hq (-b)).eq]

private theorem oneThreeFullDifference_isSymm (a d b : ℝ) :
    (oneThreeFullDifference a d b).IsSymm := by
  simp only [Matrix.IsSymm, oneThreeFullDifference, Matrix.transpose_sub,
    ← Matrix.kroneckerMap_transpose, (activeQubit_isSymm a d b).eq,
    (activeQubit_isSymm a d (-b)).eq]

private theorem oneThreeDifference_fixed (a d b : ℝ) :
    firstTranspose (oneThreeDifference a d b) = oneThreeDifference a d b := by
  ext i j
  simp only [oneThreeDifference, firstTranspose, Matrix.of_apply, Matrix.sub_apply,
    Matrix.kroneckerMap_apply, (activeQubit_isSymm a d b).apply i.1 j.1,
    (activeQubit_isSymm a d (-b)).apply i.1 j.1]

private theorem oneThree_real_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix Block Block ℝ) (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hΓ : (firstTranspose F).PosSemidef) (hΓc : (1 - firstTranspose F).PosSemidef) :
    ∃ G : Matrix Block Block ℝ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * oneThreeDifference a d b).trace < (G * oneThreeDifference a d b).trace := by
  let D := oneThreeDifference a d b
  let F' := (1/2 : ℝ) • (F + firstTranspose F)
  have hhalf : 0 ≤ (1/2 : ℝ) := by norm_num
  have hF' : F'.PosSemidef := (hF.add hΓ).smul hhalf
  have hF'c : (1 - F').PosSemidef := by
    have he : 1 - F' = (1/2 : ℝ) • ((1 - F) + (1 - firstTranspose F)) := by
      dsimp [F']
      module
    rw [he]
    exact (hFc.add hΓc).smul hhalf
  have hF'Γ : firstTranspose F' = F' := by
    ext i j
    simp only [firstTranspose, F', Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply]
    rw [add_comm]
  have hPayoff : (F' * D).trace = (F * D).trace := by
    simp only [F', Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
      firstTranspose_trace, show firstTranspose D = D from oneThreeDifference_fixed a d b,
      smul_eq_mul]
    ring
  rw [← hPayoff]
  exact oneThree_real_fixed_effect_strict a d b hd ha hb hMixed F' hF' hF'c hF'Γ

private theorem oneThreeFull_real_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix Copies Copies ℝ)
    (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hΓ : (firstTranspose F).PosSemidef) (hΓc : (1 - firstTranspose F).PosSemidef) :
    ∃ G, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * oneThreeFullDifference a d b).trace < (G * oneThreeFullDifference a d b).trace := by
  let W := oneThreeDickeEmbedding
  let E := Wᵀ * F * W
  have hIso : Wᵀ * W = 1 := oneThreeDickeEmbedding_columns
  have hΓE : firstTranspose E = Wᵀ * firstTranspose F * W :=
    localCompression_firstTranspose (1 : Matrix (Fin 2) (Fin 2) ℝ) (tripleDicke (Real.sqrt 3)) F
  have hp (T : Matrix Copies Copies ℝ) (ht : T.PosSemidef) : (Wᵀ * T * W).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using ht.conjTranspose_mul_mul_same W
  have hComp (T : Matrix Copies Copies ℝ) : Wᵀ * (1 - T) * W = 1 - Wᵀ * T * W := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hIso]
  have hE : E.PosSemidef := hp F hF
  have hEc : (1 - E).PosSemidef := hComp F ▸ hp _ hFc
  have hEΓ : (firstTranspose E).PosSemidef := hΓE.symm ▸ hp _ hΓ
  have hEΓc : (1 - firstTranspose E).PosSemidef := by
    rw [hΓE, ← hComp]
    exact hp _ hΓc
  obtain ⟨G, hG, hGc, hImprove⟩ := oneThree_real_ppt_strict a d b hd ha hb hMixed E hE hEc hEΓ hEΓc
  exact improve_effect_on_reducing_block W (oneThreeFullDifference a d b) F
    (oneThreeDifference a d b) G hIso (oneThreeFullDifference_isSymm a d b)
    (oneThreeDifference_isSymm a d b) (oneThreeDifference_intertwines a d b) hF hFc hG hGc hImprove

/-- No complex PPT effect attains the unrestricted optimum on the full first-qubit
four-copy active problem. The witness is an unrestricted binary effect. -/
theorem oneThreeFull_ppt_strict (a d b : ℝ) (hd : 0 < d) (ha : d < a)
    (hb : 0 < b) (hMixed : b ^ 2 < a * d)
    (F : Matrix Copies Copies ℂ) (hF : F.PosSemidef)
    (hFc : (1 - F).PosSemidef) (hΓ : (firstTransposeComplex F).PosSemidef)
    (hΓc : (1 - firstTransposeComplex F).PosSemidef) :
    let D := (oneThreeFullDifference a d b).map Complex.ofReal
    ∃ G : Matrix Copies Copies ℂ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * D).trace.re < (G * D).trace.re := by
  have hF'c : (1 - F.map Complex.re).PosSemidef := re_effect_complement F ▸ re_posSemidef hFc
  have hΓ'c : (1 - firstTranspose (F.map Complex.re)).PosSemidef :=
    re_effect_complement (firstTransposeComplex F) ▸ re_posSemidef hΓc
  obtain ⟨G, hG, hGc, hlt⟩ := oneThreeFull_real_ppt_strict a d b hd ha hb hMixed (F.map Complex.re)
    (re_posSemidef hF) hF'c (re_posSemidef hΓ) hΓ'c
  refine ⟨G.map Complex.ofReal, ofReal_posSemidef hG,
    ofReal_effect_complement G ▸ ofReal_posSemidef hGc, ?_⟩
  rw [trace_re_real_right, trace_re_real_right]
  simpa only [Matrix.map_map, Function.comp_def, Complex.ofReal_re, Matrix.map_id'] using hlt

/-- Four independent copies of the active Wu qubit, with the first copy singled out. -/
def fourCopy (x z : ℝ) : Matrix Copies Copies ℂ :=
  WuGibbsThreeCopyDiscrimination.qubit x z ⊗ₖ WuGibbsThreeCopyDiscrimination.threeCopy x z

/-- In the mixed noncommuting interior, every complex PPT binary effect has
strictly smaller equal-prior discrimination payoff than some unrestricted
effect on the full four-copy product space. -/
theorem oneThreeWu_ppt_strict (x z : ℝ) (hx : 0 < x) (hz : 0 < z) (hMixed : x ^ 2 + z ^ 2 < 1)
    (F : Matrix Copies Copies ℂ) (hF : F.PosSemidef) (hFc : (1 - F).PosSemidef)
    (hΓ : (firstTransposeComplex F).PosSemidef) (hΓc : (1 - firstTransposeComplex F).PosSemidef) :
    let D := fourCopy x z - fourCopy (-x) z
    ∃ G : Matrix Copies Copies ℂ, G.PosSemidef ∧ (1 - G).PosSemidef ∧
      (F * D).trace.re < (G * D).trace.re := by
  have hz₁ : z < 1 := by nlinarith [sq_nonneg x, sq_nonneg (z-1)]
  have hd : 0 < (1 - z) / 2 := by linarith
  have ha : (1 - z) / 2 < (1 + z) / 2 := by linarith
  have hb : 0 < x / 2 := by linarith
  have hp : (x / 2) ^ 2 < ((1 + z) / 2) * ((1 - z) / 2) := by nlinarith
  simpa only [oneThreeFullDifference_Wu, fourCopy] using
    oneThreeFull_ppt_strict ((1 + z) / 2) ((1 - z) / 2) (x / 2) hd ha hb hp F hF hFc hΓ hΓc

/-- The equal-prior probability of a correct decision, with `F` guessing the positive hypothesis. -/
def success (x z : ℝ) (F : Matrix Copies Copies ℂ) : ℝ :=
  ((F * fourCopy x z).trace.re + ((1 - F) * fourCopy (-x) z).trace.re) / 2

private theorem success_eq_bias (x z : ℝ) (hMixed : x ^ 2 + z ^ 2 < 1)
    (F : Matrix Copies Copies ℂ) :
    success x z F = (1 + (F * (fourCopy x z - fourCopy (-x) z)).trace.re) / 2 := by
  have hneg : (-x) ^ 2 + z ^ 2 < 1 := by simpa using hMixed
  have ht : (fourCopy (-x) z).trace = 1 := by
    rw [fourCopy, Matrix.trace_kronecker, (qubit_state (-x) z hneg).2,
      (WuGibbsThreeCopyDiscrimination.threeCopy_states x z hMixed).2.2.2, mul_one]
  simp only [success, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.trace_sub,
    ht, Complex.sub_re, Complex.one_re]
  ring

open scoped Matrix.Norms.L2Operator in
/-- The optimal unrestricted equal-prior success probability exceeds the optimal
PPT probability for the first-qubit cut of the four active copies. -/
theorem oneThreeWu_success_gap (x z : ℝ) (hx : 0 < x) (hz : 0 < z)
    (hMixed : x ^ 2 + z ^ 2 < 1) :
    let M := Matrix Copies Copies ℂ
    let effects : Set M := Set.Icc 0 1
    let ppt := {F ∈ effects | firstTransposeComplex F ∈ effects}
    ∃ P ∈ ppt, ∃ G ∈ effects,
      IsMaxOn (success x z) ppt P ∧ IsMaxOn (success x z) effects G ∧
      success x z P < success x z G := by
  dsimp only
  let M := Matrix Copies Copies ℂ
  let effects : Set M := Set.Icc 0 1
  let ppt := {F ∈ effects | firstTransposeComplex F ∈ effects}
  change ∃ P ∈ ppt, ∃ G ∈ effects, _
  have hCompact : IsCompact effects := by
    apply (isCompact_closedBall (0 : M) 1).of_isClosed_subset isClosed_Icc
    intro A hA
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg A hA.1).2 hA.2
  have hTranspose : Continuous (firstTransposeComplex : M → M) := by
    apply continuous_matrix
    intro i j
    exact continuous_id.matrix_elem (j.1, i.2) (i.1, j.2)
  have hPPT : IsCompact ppt := hCompact.inter_right (isClosed_Icc.preimage hTranspose)
  have hZero : (0 : M) ∈ effects := ⟨le_rfl, zero_le_one⟩
  have hPZero : (0 : M) ∈ ppt := ⟨hZero, hZero⟩
  have hCont : Continuous (success x z : M → ℝ) := by
    change Continuous (fun F : M => success x z F)
    simp only [success_eq_bias x z hMixed]
    exact (continuous_const.add (Complex.continuous_re.comp
      (continuous_id.mul continuous_const).matrix_trace)).div_const 2
  obtain ⟨P, hP, hMaxP⟩ := hPPT.exists_isMaxOn ⟨0, hPZero⟩ hCont.continuousOn
  obtain ⟨G, hG, hMaxG⟩ := hCompact.exists_isMaxOn ⟨0, hZero⟩ hCont.continuousOn
  have hPE : P ∈ effects := hP.1
  have hPΓ : firstTransposeComplex P ∈ effects := hP.2
  obtain ⟨J, hJ, hJc, hBetter⟩ := oneThreeWu_ppt_strict x z hx hz hMixed P
    (Matrix.nonneg_iff_posSemidef.mp hPE.1) (Matrix.le_iff.mp hPE.2)
    (Matrix.nonneg_iff_posSemidef.mp hPΓ.1) (Matrix.le_iff.mp hPΓ.2)
  have hJE : J ∈ effects := ⟨hJ.nonneg, Matrix.le_iff.mpr hJc⟩
  refine ⟨P, hP, G, hG, hMaxP, hMaxG, lt_of_lt_of_le ?_ (isMaxOn_iff.mp hMaxG J hJE)⟩
  simp only [success_eq_bias x z hMixed]
  linarith only [hBetter]

#print axioms oneThreeWu_ppt_strict
#print axioms oneThreeWu_success_gap

end D5.S3.Quantum.Measurement.WuGibbsFourCopyUnbalanced
