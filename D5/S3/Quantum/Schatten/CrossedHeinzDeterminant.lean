/- GID: D5/S3/Quantum/Schatten/CrossedHeinzDeterminant
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/CrossedHeinzDeterminant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order-three determinant violations for every nonmidpoint crossed-Heinz exponent. -/

import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.Isometry
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-! A bordered determinant construction for nonmidpoint crossed-Heinz exponents. -/

noncomputable section

open Matrix Filter Set
open scoped NNReal BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The crossed-Heinz sum with powers taken by the positive spectral calculus. -/
def crossedHeinz {n : ℕ} (t : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  CFC.rpow A t * CFC.rpow B (1 - t) + CFC.rpow B t * CFC.rpow A (1 - t)

set_option backward.isDefEq.respectTransparency false in
private theorem rpow_cont {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun M : Mat n => CFC.rpow M r) {M | 0 ≤ M} := by
  let s : ℝ≥0 := ⟨r, hr.le⟩
  have hs : 0 < s := hr
  have h := CFC.continuousOn_nnrpow (A := Mat n) s
  convert! h using 1
  funext M
  exact (CFC.nnrpow_eq_rpow (a := M) hs).symm

private theorem rpow_add_positive {n : ℕ} (A : Mat n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    CFC.rpow A (p+q) = CFC.rpow A p * CFC.rpow A q := by
  let p' : ℝ≥0 := ⟨p, hp.le⟩
  let q' : ℝ≥0 := ⟨q, hq.le⟩
  have hp' : 0 < p' := hp
  have hq' : 0 < q' := hq
  have h : CFC.nnrpow A (p'+q') = CFC.nnrpow A p' * CFC.nnrpow A q' :=
    CFC.nnrpow_add hp' hq'
  rw [show CFC.nnrpow A (p'+q') = CFC.rpow A (p+q) from CFC.nnrpow_eq_rpow (add_pos hp' hq'),
      show CFC.nnrpow A p' = CFC.rpow A p from CFC.nnrpow_eq_rpow hp',
      show CFC.nnrpow A q' = CFC.rpow A q from CFC.nnrpow_eq_rpow hq'] at h
  exact h

theorem rpow_spectral {n : ℕ} {A : Mat n} (hA : A.PosSemidef)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (a : Fin n → ℝ)
    (h : A = U.val * diagonal (fun i => (a i : ℂ)) * U.valᴴ) (r : ℝ) :
    CFC.rpow A r = U.val * diagonal (fun i => (↑(a i ^ r) : ℂ)) * U.valᴴ := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq]
  simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal, Matrix.star_eq_conjTranspose] using
    hA.isHermitian.cfc_eq_any_unitary (U := U) (D := a)
      (by simpa [Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        Matrix.star_eq_conjTranspose] using h) (fun x : ℝ => x^r)

theorem shifted_strict {n : ℕ} (S : Mat n) (hS : 0 ≤ S)
    {δ : ℝ} (hδ : 0 < δ) : IsStrictlyPositive (S + δ • (1 : Mat n)) := by
  apply IsStrictlyPositive.nonneg_add hS
  have hs : (0 : ℝ) < δ := hδ
  have hunit : IsUnit (algebraMap ℝ (Mat n) δ) :=
    (isUnit_iff_ne_zero.mpr hs.ne').map (algebraMap ℝ (Mat n))
  have hnonneg : 0 ≤ algebraMap ℝ (Mat n) δ := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hs.le zero_le_one
  simpa only [Algebra.algebraMap_eq_smul_one] using hunit.isStrictlyPositive hnonneg

private def corner {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ) (hU : Uᴴ*U=1) :
    Mat m →⋆ₙₐ[ℂ] Mat n where
  toFun M := U*M*Uᴴ
  map_zero' := by simp
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' M N := by
    change U * (M * N) * Uᴴ = (U * M * Uᴴ) * (U * N * Uᴴ)
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U (N * Uᴴ), hU, Matrix.one_mul]
  map_smul' c M := by
    change U * (c • M) * Uᴴ = c • (U * M * Uᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  map_star' M := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem corner_rpow {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ)
    (hU : Uᴴ*U=1) (M : Mat m) (hM : M.PosSemidef) {r : ℝ} (hr : 0 < r) :
    CFC.rpow (U*M*Uᴴ) r = U*CFC.rpow M r*Uᴴ := by
  let φ := corner U hU
  let s : ℝ≥0 := ⟨r,hr.le⟩
  have hs : 0 < s := hr
  have hUM := hM.mul_mul_conjTranspose_same U
  have hφ : Continuous φ := by
    change Continuous (fun M : Mat m => U*M*Uᴴ)
    apply continuous_matrix
    intro i j
    simp only [Matrix.mul_apply]
    fun_prop
  have hbridge (F : Mat n) : CFC.rpow F r = CFC.nnrpow F s :=
    (CFC.nnrpow_eq_rpow (a := F) hs).symm
  have hbridge' : CFC.rpow M r = CFC.nnrpow M s := (CFC.nnrpow_eq_rpow (a := M) hs).symm
  rw [hbridge _, hbridge']
  change (U * M * Uᴴ) ^ s = U * M ^ s * Uᴴ
  rw [CFC.nnrpow_eq_cfcₙ_real _ s hUM.nonneg, CFC.nnrpow_eq_cfcₙ_real _ s hM.nonneg]
  exact (φ.map_cfcₙ (fun x : ℝ => x^r) M
    (Real.continuous_rpow_const hr.le).continuousOn
    (Real.zero_rpow hr.ne') hφ hM.isHermitian.isSelfAdjoint
    hUM.isHermitian.isSelfAdjoint).symm

private def graph (w : Fin 2 → ℂ) (ε : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![1,0;0,1; (ε : ℂ)*star (w 0), (ε : ℂ)*star (w 1)]

private theorem graph_injective (w : Fin 2 → ℂ) (ε : ℝ) :
    Function.Injective (graph w ε).mulVec := by
  intro x y h
  funext i
  fin_cases i
  · simpa [graph, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · simpa [graph, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

private def graphGram (w : Fin 2 → ℂ) (ε : ℝ) : Mat 2 := (graph w ε)ᴴ * graph w ε

private theorem graphGram_strict (w : Fin 2 → ℂ) (ε : ℝ) :
    IsStrictlyPositive (graphGram w ε) :=
  (Matrix.PosDef.conjTranspose_mul_self _ (graph_injective w ε)).isStrictlyPositive

private theorem graphGram_zero (w : Fin 2 → ℂ) : graphGram w 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphGram, graph, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

private def middlePower (Q : Mat 2) (w : Fin 2 → ℂ) (ε r : ℝ) : Mat 2 :=
  let G := graphGram w ε
  let H := CFC.rpow G (1/2 : ℝ)
  let R := CFC.rpow G (-(1/2) : ℝ)
  R * CFC.rpow (H*Q*H) r * R

private theorem graph_power (Q : Mat 2) (hQ : Q.PosDef) (w : Fin 2 → ℂ) (ε : ℝ)
    {r : ℝ} (hr : 0 < r) :
    CFC.rpow (graph w ε * Q * (graph w ε)ᴴ) r =
      graph w ε * middlePower Q w ε r * (graph w ε)ᴴ := by
  let T := graph w ε
  let G := graphGram w ε
  let H := CFC.rpow G (1/2 : ℝ)
  let R := CFC.rpow G (-(1/2) : ℝ)
  let U := T*R
  have hG : IsStrictlyPositive G := graphGram_strict w ε
  have hHs : Hᴴ = H :=
    (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg : 0 ≤ H)).star_eq
  have hRs : Rᴴ = R :=
    (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg : 0 ≤ R)).star_eq
  have hRH : R * H = 1 := by
    change G ^ (-(1/2) : ℝ) * G ^ (1/2 : ℝ) = 1
    rw [← CFC.rpow_add hG.isUnit, neg_add_cancel, CFC.rpow_zero G hG.nonneg]
  have hHR : H * R = 1 := by
    change G ^ (1/2 : ℝ) * G ^ (-(1/2) : ℝ) = 1
    rw [← CFC.rpow_add hG.isUnit, add_neg_cancel, CFC.rpow_zero G hG.nonneg]
  have hU : Uᴴ*U=1 := by
    dsimp only [U]
    rw [Matrix.conjTranspose_mul, hRs]
    calc
      (R * Tᴴ) * (T * R) = R * G * R := by
        change (R * Tᴴ) * (T * R) = R * (Tᴴ * T) * R
        simp only [Matrix.mul_assoc]
      _ = 1 := CFC.conjugate_rpow_neg_one_half G hG
  have hΨ : (H*Q*H).PosSemidef := by
    simpa [hHs] using hQ.posSemidef.mul_mul_conjTranspose_same H
  have hB : T * Q * Tᴴ = U * (H * Q * H) * Uᴴ := by
    simp only [U, Matrix.conjTranspose_mul, hRs, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R H (Q * (H * (R * Tᴴ))), hRH, Matrix.one_mul,
      ← Matrix.mul_assoc H R Tᴴ, hHR, Matrix.one_mul]
  change CFC.rpow (T * Q * Tᴴ) r = T * (R * CFC.rpow (H * Q * H) r * R) * Tᴴ
  rw [hB, corner_rpow U hU _ hΨ hr]
  simp only [U, Matrix.conjTranspose_mul, hRs, Matrix.mul_assoc]

private theorem middle_cont (Q : Mat 2) (hQ : Q.PosDef) (w : Fin 2 → ℂ)
    {r : ℝ} (hr : 0 < r) : Continuous (fun ε => middlePower Q w ε r) := by
  have hT : Continuous (fun ε => graph w ε) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [graph] <;> fun_prop
  have hG : Continuous (graphGram w) := by
    unfold graphGram
    fun_prop
  have hH : Continuous (fun ε => CFC.rpow (graphGram w ε) (1/2 : ℝ)) := by
    apply ContinuousOn.comp_continuous (rpow_cont (by norm_num)) hG
    intro ε
    exact (graphGram_strict w ε).nonneg
  have hR : Continuous (fun ε => CFC.rpow (graphGram w ε) (-(1/2) : ℝ)) :=
    (CFC.continuousOn_rpow (A := Mat 2) (-(1/2) : ℝ)).comp_continuous hG
      (fun ε => graphGram_strict w ε)
  let Φ : ℝ → Mat 2 := fun ε =>
    CFC.rpow (graphGram w ε) (1/2 : ℝ)*Q*CFC.rpow (graphGram w ε) (1/2 : ℝ)
  have hΦ : Continuous Φ := (hH.mul continuous_const).mul hH
  have hpow : Continuous (fun ε => CFC.rpow (Φ ε) r) := by
    apply ContinuousOn.comp_continuous (rpow_cont hr) hΦ
    intro ε
    let a := CFC.rpow (graphGram w ε) (1/2 : ℝ)
    have ha : aᴴ = a := (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg : 0 ≤ a)).star_eq
    change 0 ≤ a * Q * a
    simpa only [ha] using (hQ.posSemidef.mul_mul_conjTranspose_same a).nonneg
  exact (hR.mul hpow).mul hR

private theorem middle_zero (Q : Mat 2) (w : Fin 2 → ℂ) (r : ℝ) :
    middlePower Q w 0 r = CFC.rpow Q r := by
  simp [middlePower, graphGram_zero, CFC.rpow_eq_pow, CFC.one_rpow]

private def quad (M : Mat 2) (z : Fin 2 → ℂ) : ℂ := star z ⬝ᵥ (M *ᵥ z)

private theorem adj_add (X Y : Mat 2) : (X+Y).adjugate = X.adjugate+Y.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]

private theorem quad_smul (M : Mat 2) (a : ℂ) (w : Fin 2 → ℂ) :
    quad (a • M) w = a * quad M w := by
  simp [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem adj_quad (M : Mat 2) (z : Fin 2 → ℂ) :
    quad M.adjugate ![-star (z 1), star (z 0)] = quad M z := by
  simp [quad, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem quad_adj_middle (X Y : Mat 2) (w : Fin 2 → ℂ) :
    quad (Y*(X+Y).adjugate*X) w =
      quad (X.det • Y + Y.det • X) w := by
  have hx : Y * X.adjugate * X = X.det • Y := by
    rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hy : Y * Y.adjugate * X = Y.det • X := by
    rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  rw [adj_add, Matrix.mul_add, Matrix.add_mul, hx, hy]

private theorem graph_zero_isometry (w : Fin 2 → ℂ) :
    (graph w 0)ᴴ * graph w 0 = 1 := graphGram_zero w

private theorem graph_overlap (w : Fin 2 → ℂ) (ε : ℝ) :
    (graph w 0)ᴴ * graph w ε = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graph, Matrix.mul_apply, Fin.sum_univ_three]

private theorem graph_entries (M : Mat 2) (w : Fin 2 → ℂ) (a b : ℝ) :
    graph w a * M * (graph w b)ᴴ =
    !![M 0 0, M 0 1, (b : ℂ) * (M 0 0 * w 0 + M 0 1 * w 1);
       M 1 0, M 1 1, (b : ℂ) * (M 1 0 * w 0 + M 1 1 * w 1);
       (a : ℂ) * (star (w 0) * M 0 0 + star (w 1) * M 1 0),
       (a : ℂ) * (star (w 0) * M 0 1 + star (w 1) * M 1 1),
       (a : ℂ) * (b : ℂ) * quad M w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [graph, quad, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero',
      Matrix.cons_val_succ', Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, star_mul, star_star, Complex.star_def, map_mul,
      Complex.conj_ofReal, Complex.conj_conj, map_zero, map_one, mul_zero, zero_mul,
      zero_add, add_zero, mul_one, one_mul] <;> ring

private theorem crossed_border_det (P Q X Y : Mat 2) (w : Fin 2 → ℂ) (ε : ℝ) :
    ((graph w 0 * P * (graph w 0)ᴴ) * (graph w ε * X * (graph w ε)ᴴ) +
     (graph w ε * Y * (graph w ε)ᴴ) * (graph w 0 * Q * (graph w 0)ᴴ)).det =
       -((ε : ℂ)^2) * quad ((Y*Q)*(P*X+Y*Q).adjugate*(P*X)) w := by
  have overlap' : (graph w ε)ᴴ * graph w 0 = 1 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose (graph_overlap w ε)
  have collapse (a b c d : ℝ) (M N : Mat 2)
      (h : (graph w b)ᴴ * graph w c = 1) :
      (graph w a * M * (graph w b)ᴴ) * (graph w c * N * (graph w d)ᴴ) =
        graph w a * (M * N) * (graph w d)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (graph w b)ᴴ (graph w c), h, Matrix.one_mul]
  rw [collapse 0 0 ε ε P X (graph_overlap w ε), collapse ε ε 0 0 Y Q overlap']
  generalize P * X = F
  generalize Y * Q = G
  rw [graph_entries F w 0 ε, graph_entries G w ε 0]
  simp only [Matrix.det_fin_three, Matrix.adjugate_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Matrix.of_apply, quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_add, add_zero]
  ring

private theorem graph_sum_det (P Q : Mat 2) (w : Fin 2 → ℂ) (ε : ℝ) :
    ((graph w 0 * P * (graph w 0)ᴴ) + (graph w ε * Q * (graph w ε)ᴴ)).det =
      ((ε : ℂ)^2) * quad (P.det • Q + Q.det • P) w := by
  rw [graph_entries P w 0 0, graph_entries Q w ε ε]
  simp only [Matrix.det_fin_three, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_add, add_zero]
  ring

private theorem inverse_power (P : Mat 2) (hP : P.PosDef) {r : ℝ} (hr : 0 < r) :
    (CFC.rpow P r)⁻¹ = CFC.rpow P⁻¹ r := by
  have hInv : P⁻¹ = CFC.rpow P (-1 : ℝ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse P]
    exact CFC.inverse_eq_rpow_neg_one hP.isStrictlyPositive
  calc
    (CFC.rpow P r)⁻¹ = CFC.rpow P (-r) := by
      rw [Matrix.nonsing_inv_eq_ringInverse (CFC.rpow P r)]
      exact CFC.inverse_rpow P r hr.ne' hP.isStrictlyPositive
    _ = CFC.rpow P⁻¹ r := by
      rw [hInv]
      simpa only [neg_one_mul, CFC.rpow_eq_pow] using
        (CFC.rpow_rpow P (-1) r (by norm_num) hP.isStrictlyPositive).symm

private theorem adj_of_inverse (X : Mat 2) :
    X⁻¹.adjugate = X.det⁻¹ • X := by
  rw [Matrix.inv_def, Matrix.adjugate_smul, Matrix.adjugate_adjugate X (by decide)]
  simp [Ring.inverse_eq_inv]


private theorem adj_combine (X Y : Mat 2) (hX : IsUnit X) (hY : IsUnit Y) :
    X.det • Y + Y.det • X = (X.det*Y.det) • (X⁻¹+Y⁻¹).adjugate := by
  have hx := ((Matrix.isUnit_iff_isUnit_det X).mp hX).ne_zero
  have hy := ((Matrix.isUnit_iff_isUnit_det Y).mp hY).ne_zero
  rw [adj_add, adj_of_inverse X, adj_of_inverse Y, smul_add]
  simp only [smul_smul]
  rw [show X.det*Y.det*X.det⁻¹=Y.det by field_simp,
      show X.det*Y.det*Y.det⁻¹=X.det by field_simp, add_comm]

private theorem cross_adjoint {n : ℕ} (A B : Mat n) (t : ℝ) :
    (crossedHeinz t A B)ᴴ = crossedHeinz (1-t) A B := by
  have hs (M : Mat n) (r : ℝ) : (CFC.rpow M r)ᴴ = CFC.rpow M r := by
    simpa [← Matrix.star_eq_conjTranspose] using
      (IsSelfAdjoint.of_nonneg (CFC.rpow_nonneg : 0 ≤ CFC.rpow M r)).star_eq
  simp only [crossedHeinz, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hs,
    show 1-(1-t)=t by ring, add_comm]

private theorem quad_adjoint (M : Mat 2) (z : Fin 2 → ℂ) : quad Mᴴ z = star (quad M z) := by
  simp [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_mul]
  ring

private theorem lift_violation (U V : Mat 2) (hU : U.PosDef) (hV : V.PosDef)
    (z : Fin 2 → ℂ) {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t)
    (hgap : ‖quad (U+V) z‖ < ‖quad (crossedHeinz t U V) z‖) :
    ∃ A B : Mat 3, A.PosSemidef ∧ B.PosSemidef ∧
      ‖(A+B).det‖ < ‖(crossedHeinz t A B).det‖ := by
  let P := U⁻¹
  let Q := V⁻¹
  let w : Fin 2 → ℂ := ![-star (z 1), star (z 0)]
  have hP : P.PosDef := hU.inv
  have hQ : Q.PosDef := hV.inv
  have hPi : P⁻¹=U := Matrix.nonsing_inv_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU.isUnit)
  have hQi : Q⁻¹=V := Matrix.nonsing_inv_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit)
  let X : ℝ → Mat 2 := fun ε => CFC.rpow P t * middlePower Q w ε (1-t)
  let Y : ℝ → Mat 2 := fun ε => middlePower Q w ε t * CFC.rpow P (1-t)
  let N : ℝ → ℂ := fun ε => quad ((X ε).det • Y ε + (Y ε).det • X ε) w
  let D : ℂ := quad (P.det • Q + Q.det • P) w
  have hX0 : X 0 = CFC.rpow P t * CFC.rpow Q (1-t) := by simp [X,middle_zero]
  have hY0 : Y 0 = CFC.rpow Q t * CFC.rpow P (1-t) := by simp [Y,middle_zero]
  have hXunit : IsUnit (X 0) := by
    rw [hX0]
    exact (IsStrictlyPositive.rpow P t hP.isStrictlyPositive).isUnit.mul (IsStrictlyPositive.rpow Q (1-t) hQ.isStrictlyPositive).isUnit
  have hYunit : IsUnit (Y 0) := by
    rw [hY0]
    exact (IsStrictlyPositive.rpow Q t hQ.isStrictlyPositive).isUnit.mul (IsStrictlyPositive.rpow P (1-t) hP.isStrictlyPositive).isUnit
  have hprod : (X 0).det*(Y 0).det = P.det*Q.det := by
    rw [hX0,hY0,det_mul,det_mul]
    have hp : (CFC.rpow P t).det*(CFC.rpow P (1-t)).det=P.det := by
      rw [← det_mul, ← rpow_add_positive P ht hq, show t+(1-t)=1 by ring]
      exact congrArg Matrix.det (CFC.rpow_one P hP.posSemidef.nonneg)
    have hq' : (CFC.rpow Q t).det*(CFC.rpow Q (1-t)).det=Q.det := by
      rw [← det_mul, ← rpow_add_positive Q ht hq, show t+(1-t)=1 by ring]
      exact congrArg Matrix.det (CFC.rpow_one Q hQ.posSemidef.nonneg)
    linear_combination
      ((CFC.rpow Q t).det*(CFC.rpow Q (1-t)).det)*hp + P.det*hq'
  have hcross : (X 0)⁻¹+(Y 0)⁻¹ = crossedHeinz (1-t) U V := by
    rw [hX0,hY0,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      inverse_power P hP ht,inverse_power Q hQ hq,
      inverse_power Q hQ ht,inverse_power P hP hq,hPi,hQi]
    simp [crossedHeinz, show 1-(1-t)=t by ring, add_comm]
  have hN0 : N 0 = (P.det*Q.det) * quad (crossedHeinz (1-t) U V) z := by
    unfold N
    rw [adj_combine _ _ hXunit hYunit, hprod,hcross,quad_smul]
    exact congrArg ((P.det*Q.det) * ·) (adj_quad _ z)
  have hD : D = (P.det*Q.det) * quad (U+V) z := by
    unfold D
    rw [adj_combine _ _ hP.isUnit hQ.isUnit,hPi,hQi,quad_smul]
    exact congrArg ((P.det*Q.det) * ·) (adj_quad _ z)
  have h0 : ‖D‖ < ‖N 0‖ := by
    rw [hD,hN0,← cross_adjoint,quad_adjoint]
    simp only [norm_mul, norm_star]
    exact mul_lt_mul_of_pos_left hgap
      (mul_pos (norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit).ne_zero)
        (norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit).ne_zero))
  have hmid1 : Continuous (fun ε => middlePower Q w ε t) := middle_cont Q hQ w ht
  have hmid2 : Continuous (fun ε => middlePower Q w ε (1-t)) := middle_cont Q hQ w hq
  have hNcont : Continuous (fun ε => ‖N ε‖) := by
    dsimp [N,X,Y,quad]
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ‖D‖ < ‖N ε‖ :=
    hNcont.continuousAt.tendsto.eventually (Ioi_mem_nhds h0)
  have hev' := (hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0)
  obtain ⟨ε, hεgap, hε⟩ := hev'.exists
  let A := graph w 0*P*(graph w 0)ᴴ
  let B := graph w ε*Q*(graph w ε)ᴴ
  refine ⟨A,B,hP.posSemidef.mul_mul_conjTranspose_same _,
    hQ.posSemidef.mul_mul_conjTranspose_same _,?_⟩
  have hA : ∀ r : ℝ, 0 < r → CFC.rpow A r = graph w 0*CFC.rpow P r*(graph w 0)ᴴ :=
    fun _ hr => corner_rpow _ (graph_zero_isometry w) P hP.posSemidef hr
  have hC : (crossedHeinz t A B).det = -((ε : ℂ)^2)*N ε := by
    unfold crossedHeinz
    rw [hA t ht,hA (1-t) hq,graph_power Q hQ w ε ht,graph_power Q hQ w ε hq,
      crossed_border_det,quad_adj_middle] <;> rfl
  have hS : (A+B).det = (ε : ℂ)^2*D := graph_sum_det P Q w ε
  rw [hS,hC,norm_mul,norm_mul,norm_neg]
  exact mul_lt_mul_of_pos_left hεgap (norm_pos_iff.mpr
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hε))))

private def witnessU (L : ℝ) : Mat 2 := diagonal ![(↑(L^2) : ℂ),0]

private def witnessV : Mat 2 :=
  vecMulVec (![3/5,4/5] : Fin 2 → ℂ) (star (![3/5,4/5] : Fin 2 → ℂ))

private def witnessZ (L : ℝ) : Fin 2 → ℂ := ![1, (↑((5*L-3)/4) : ℂ)]

private theorem witnessU_psd (L : ℝ) : (witnessU L).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i
  · change (0 : ℂ) ≤ ((L ^ 2 : ℝ) : ℂ)
    exact Complex.zero_le_real.mpr (sq_nonneg L)
  · simp

private theorem witnessV_psd : witnessV.PosSemidef := Matrix.posSemidef_vecMulVec_self_star _

private theorem witnessU_power (L : ℝ) (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    CFC.rpow (witnessU L) r = diagonal ![(↑(L^(2*r)) : ℂ),0] := by
  let e : Fin 2 → ℝ := ![L^2,0]
  let I : Matrix.unitaryGroup (Fin 2) ℂ := 1
  have he : (fun i => (e i : ℂ)) = ![(↑(L^2) : ℂ),0] := by
    funext i
    fin_cases i <;> simp [e]
  have hD : witnessU L = I.val * diagonal (fun i => (e i : ℂ)) * I.valᴴ := by
    simp [witnessU,I,he]
  have hdiag : (fun i => (↑(e i ^ r) : ℂ)) = ![(↑(L^(2*r)) : ℂ),0] := by
    funext i
    fin_cases i
    · exact congrArg Complex.ofReal (Real.rpow_natCast_mul hL.le 2 r).symm
    · simp [e, Real.zero_rpow hr.ne']
  rw [rpow_spectral (witnessU_psd L) I e hD r, hdiag]
  simp [I]

private theorem witnessV_power {r : ℝ} (hr : 0 < r) :
    CFC.rpow witnessV r = witnessV := by
  let W₀ : Mat 2 := !![3/5,-4/5;4/5,3/5]
  have hW₀ : W₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [W₀,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.star_eq_conjTranspose] <;> norm_num [Complex.conj_ofNat]
  let W : Matrix.unitaryGroup (Fin 2) ℂ := ⟨W₀,hW₀⟩
  let e : Fin 2 → ℝ := ![1,0]
  have hD : witnessV = W.val * diagonal (fun i => (e i : ℂ)) * W.valᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [witnessV, W, W₀, e, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
        vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num [Complex.star_def]
  have hdiag : (fun i => (↑(e i ^ r) : ℂ)) = (fun i => (e i : ℂ)) := by
    funext i
    fin_cases i <;> simp [e, Real.one_rpow, Real.zero_rpow hr.ne']
  rw [rpow_spectral witnessV_psd W e hD r, hdiag]
  exact hD.symm

private theorem witness_gap {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t) (hm : t ≠ 1/2) :
    ∃ U V : Mat 2, U.PosDef ∧ V.PosDef ∧ ∃ z,
      ‖quad (U+V) z‖ < ‖quad (crossedHeinz t U V) z‖ := by
  let r := |2*t-1|
  have hr : 0 < r := abs_pos.mpr (by intro h; apply hm; linarith)
  obtain ⟨l, hl, hlarge⟩ := Filter.exists_lt_of_tendsto_atTop
    ((_root_.tendsto_rpow_atTop hr).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop))
    (2 : ℕ) (10/3 : ℝ)
  let L : ℝ := l
  have hL : 0 < L := by
    change 0 < (l : ℝ)
    exact_mod_cast (show 0 < l by omega)
  have hsum : (10/3 : ℝ)*L < L^(2*t)+L^(2*(1-t)) := by
    have hl' : (10/3 : ℝ)*L < L^r*L := mul_lt_mul_of_pos_right hlarge hL
    have heL : L^r*L = L^(r+1) := by
      rw [Real.rpow_add hL, Real.rpow_one]
    rw [heL] at hl'
    by_cases hp : 0 ≤ 2*t-1
    · have h : r+1=2*t := by dsimp [r]; rw [abs_of_nonneg hp]; ring
      have hb : (10/3 : ℝ)*L < L^(2*t) := by simpa [h,Real.rpow_one] using hl'
      linarith [Real.rpow_pos_of_pos hL (2*(1-t))]
    · have h : r+1=2*(1-t) := by dsimp [r]; rw [abs_of_neg (lt_of_not_ge hp)]; ring
      have hb : (10/3 : ℝ)*L < L^(2*(1-t)) := by simpa [h,Real.rpow_one] using hl'
      linarith [Real.rpow_pos_of_pos hL (2*t)]
  let z := witnessZ L
  have hS : quad (witnessU L+witnessV) z = ((2*L^2 : ℝ) : ℂ) := by
    simp only [quad, witnessZ, z, witnessU, witnessV, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.diagonal_apply, vecMulVec_apply, Pi.star_apply]
    norm_num [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_div] <;> ring
  have hC : quad (crossedHeinz t (witnessU L) witnessV) z =
      (↑((3/5 : ℝ)*L*(L^(2*t)+L^(2*(1-t)))) : ℂ) := by
    unfold crossedHeinz
    rw [witnessU_power L hL ht, witnessU_power L hL hq,
      witnessV_power ht, witnessV_power hq]
    simp only [quad, witnessZ, z, witnessV, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.sum_univ_two, vecMulVec_apply, Pi.star_apply]
    norm_num [Complex.star_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_div] <;> ring
  have hbase : ‖quad (witnessU L+witnessV) z‖ <
      ‖quad (crossedHeinz t (witnessU L) witnessV) z‖ := by
    rw [hS,hC,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc
      2*L^2 = (3/5 : ℝ)*L*((10/3 : ℝ)*L) := by ring
      _ < (3/5 : ℝ)*L*(L^(2*t)+L^(2*(1-t))) :=
        mul_lt_mul_of_pos_left hsum (by positivity)
  let U : ℝ → Mat 2 := fun δ => witnessU L + δ • 1
  let V : ℝ → Mat 2 := fun δ => witnessV + δ • 1
  have hUp (δ : ℝ) (hδ : 0 ≤ δ) : 0 ≤ U δ :=
    add_nonneg (witnessU_psd L).nonneg (smul_nonneg hδ zero_le_one)
  have hVp (δ : ℝ) (hδ : 0 ≤ δ) : 0 ≤ V δ :=
    add_nonneg witnessV_psd.nonneg (smul_nonneg hδ zero_le_one)
  have hu : Continuous U := by dsimp [U]; fun_prop
  have hv : Continuous V := by dsimp [V]; fun_prop
  have hUpow (s : ℝ) (hs : 0 < s) :
      ContinuousOn (fun δ => CFC.rpow (U δ) s) (Ici (0 : ℝ)) :=
    (rpow_cont hs).comp hu.continuousOn (fun δ hδ => hUp δ hδ)
  have hVpow (s : ℝ) (hs : 0 < s) :
      ContinuousOn (fun δ => CFC.rpow (V δ) s) (Ici (0 : ℝ)) :=
    (rpow_cont hs).comp hv.continuousOn (fun δ hδ => hVp δ hδ)
  let F : ℝ → ℝ := fun δ =>
    ‖quad (crossedHeinz t (U δ) (V δ)) z‖ - ‖quad (U δ+V δ) z‖
  have hquad : Continuous (fun M : Mat 2 => quad M z) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hcross : ContinuousOn (fun δ => crossedHeinz t (U δ) (V δ)) (Ici 0) :=
    ((hUpow t ht).mul (hVpow (1-t) hq)).add ((hVpow t ht).mul (hUpow (1-t) hq))
  have hF : ContinuousOn F (Ici 0) :=
    ((hquad.comp_continuousOn hcross).norm).sub
      ((hquad.comp (hu.add hv)).norm.continuousOn)
  have hF0 : 0 < F 0 := by simpa [F,U,V] using sub_pos.mpr hbase
  have hclim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    (hF 0 (by simp)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have he := (hclim.eventually (Ioi_mem_nhds hF0)).and
    (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)
  obtain ⟨δ, hδF, hδ⟩ := he.exists
  exact ⟨U δ, V δ, (shifted_strict _ (witnessU_psd L).nonneg hδ).posDef,
    (shifted_strict _ witnessV_psd.nonneg hδ).posDef, z, sub_pos.mp hδF⟩

/-- Every nonmidpoint exponent in the open unit interval has a strict determinant violation
in dimension three for complex positive semidefinite inputs. -/
theorem crossedDeterminantCounterexample {t : ℝ} (ht : 0 < t) (hq : 0 < 1-t)
    (hm : t ≠ 1/2) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A.PosSemidef ∧ B.PosSemidef ∧
      ‖(A+B).det‖ < ‖(crossedHeinz t A B).det‖ := by
  obtain ⟨U, V, hU, hV, z, hz⟩ := witness_gap ht hq hm
  exact lift_violation U V hU hV z ht hq hz

end D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization
