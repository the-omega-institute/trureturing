/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/FrameAlignment
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projection on a tight frame bounds the error of a linear alignment. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.FrameTransfer
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Linear alignment to a tight frame -/

namespace KLLChordalGap

open Matrix Finset
open scoped BigOperators

private theorem transpose_smul_real {I J : Type*} (c : ℝ) (A : Matrix I J ℝ) :
    (c • A)ᵀ = c • Aᵀ := rfl

private theorem trace_mul_transpose_squares {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) :
    trace (A * Aᵀ) = ∑ i, ∑ j, (A i j)^2 := by
  simp only [trace, Matrix.diag, mul_apply, transpose_apply, pow_two]

private theorem trace_sub_square {I : Type*} [Fintype I] (B D : Matrix I I ℝ) :
    trace ((B-D)*(B-D)) = trace (B*B) - 2 * trace (B*D) + trace (D*D) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_mul_comm D B]
  ring

/-- Projecting the rows of an approximate frame onto the row space of a tight
reference frame costs at most the squared Gram error divided by twice the
tight frame constant. The trace identity also retains the nonnegative
frame-operator error of the approximate frame. -/
theorem frame_projection_error {K J : Type*} [Fintype K] [Fintype J] [DecidableEq K]
    [DecidableEq J] (Y V : Matrix K J ℝ) {T : ℝ} (hT : 0 < T)
    (hV : V * Vᵀ = T • (1 : Matrix K K ℝ)) :
    let Z := (T⁻¹ • (Y * Vᵀ)) * V
    (∑ i, ∑ j, ((Y - Z) i j)^2) ≤
      (∑ i, ∑ j, ((Yᵀ * Y - Vᵀ * V) i j)^2) / (2 * T) := by
  dsimp only
  let C := Y * Yᵀ
  let A := Yᵀ * Y
  let H := Vᵀ * V
  let P := T⁻¹ • H
  let Z := Y * P
  let S : Matrix K K ℝ := T • (1 : Matrix K K ℝ)
  have hA : Aᵀ = A := by simp [A, transpose_mul]
  have hH : Hᵀ = H := by simp [H, transpose_mul]
  have hC : Cᵀ = C := by simp [C, transpose_mul]
  have hS : Sᵀ = S := by simp [S, transpose_smul_real]
  have hP : Pᵀ = P := by simp only [P, transpose_smul_real, hH]
  have hH₂ : H * H = T • H := by
    calc
      _ = Vᵀ * (V * Vᵀ) * V := by simp only [H, Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hP₂ : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, hH₂, smul_smul]
    rw [inv_mul_cancel₀ hT.ne', mul_one]
  have hzt : (T⁻¹ • (Y * Vᵀ)) * V = Z := by
    simp only [Z, P, H, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rw [hzt, ← trace_mul_transpose_squares, ← trace_mul_transpose_squares]
  change trace ((Y - Z) * (Y - Z)ᵀ) ≤ trace ((A-H) * (A-H)ᵀ) / (2*T)
  have hY : (Y - Z) * (Y - Z)ᵀ = C - (Y * P) * Yᵀ := by
    rw [transpose_sub, show Zᵀ = P * Yᵀ by simp only [Z, transpose_mul, hP]]
    simp only [Z, C, Matrix.sub_mul, Matrix.mul_sub]
    have h : Y * P * (P * Yᵀ) = Y * P * Yᵀ := by
      calc
        _ = Y * (P * P) * Yᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP₂]
    rw [h, ← Matrix.mul_assoc Y P Yᵀ]
    abel
  have hcc : trace (A * A) = trace (C * C) := by
    calc
      _ = trace (Yᵀ * (Y * Yᵀ * Y)) := by simp only [C, A, Matrix.mul_assoc]
      _ = trace ((Y * Yᵀ * Y) * Yᵀ) := trace_mul_comm _ _
      _ = _ := by simp only [C, Matrix.mul_assoc]
  have hhh : trace (H * H) = trace (S * S) := by
    calc
      _ = trace (Vᵀ * (V * Vᵀ * V)) := by simp only [H, Matrix.mul_assoc]
      _ = trace ((V * Vᵀ * V) * Vᵀ) := trace_mul_comm _ _
      _ = trace ((V * Vᵀ) * (V * Vᵀ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV]
  have hAH : trace (A * H) = T * trace (Y * P * Yᵀ) := by
    have hTP : T • P = H := by
      dsimp [P]
      rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    calc
      _ = trace (Y * H * Yᵀ) := by
        calc
          _ = trace (Yᵀ * (Y * H)) := by simp only [A, Matrix.mul_assoc]
          _ = _ := trace_mul_comm _ _
      _ = _ := by rw [← hTP, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have hCS : trace (C * S) = T * trace C := by
    simp only [S, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  have h₀ : 0 ≤ trace ((C-S)*(C-S)) := by
    have he : (C-S)ᵀ = C-S := by rw [transpose_sub, hC, hS]
    have hpos : 0 ≤ trace ((C-S)*(C-S)ᵀ) := by
      rw [trace_mul_transpose_squares]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    simpa only [he] using hpos
  rw [hY, trace_sub, transpose_sub, hA, hH, le_div_iff₀ (by positivity)]
  rw [trace_sub_square A H, hcc, hhh, hAH]
  rw [trace_sub_square C S, hCS] at h₀
  nlinarith only [h₀]


private theorem matrix_dot_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ dot x x :=
  sum_nonneg fun i _ => mul_self_nonneg _

private theorem matrix_dot_eq_zero {d : ℕ} (x : Fin d → ℝ) (h : dot x x = 0) :
    x = 0 := by
  ext i
  have hi : (x i)^2 ≤ ∑ j, (x j)^2 :=
    single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  simp only [pow_two] at hi
  change x i * x i ≤ dot x x at hi
  rw [h] at hi
  change x i = 0
  nlinarith only [hi]

private theorem matrix_pair_bound {J : Type*} [Fintype J] (E : Matrix J J ℝ)
    (x : J → ℝ) {g : ℝ} (hg : 0 ≤ g) (hG : (∑ i, ∑ j, (E i j)^2) ≤ g^2) :
    |dotProduct x (E *ᵥ x)| ≤ g * dotProduct x x := by
  have he : dotProduct x (E *ᵥ x) = ∑ i, ∑ j, (x i * x j) * E i j := by
    change (∑ i, x i * (∑ j, E i j*x j)) = _
    simp_rw [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hx : 0 ≤ dotProduct x x := sum_nonneg fun i _ => mul_self_nonneg _
  have hs : (∑ i, ∑ j, (x i*x j)^2) = (dotProduct x x)^2 := by
    unfold dotProduct
    simp_rw [mul_pow, ← mul_sum]
    rw [← sum_mul, pow_two, show (∑ j, x j^2) = ∑ j, x j*x j by simp only [pow_two]]
  have hc : (∑ i, ∑ j, (x i*x j) * E i j)^2 ≤
      (∑ i, ∑ j, (x i*x j)^2) * (∑ i, ∑ j, (E i j)^2) := by
    simpa only [Fintype.sum_prod_type] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset (J × J)) (fun ij => x ij.1*x ij.2)
        (fun ij => E ij.1 ij.2)
  rw [he]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hg hx)).mp
  rw [sq_abs, mul_pow, mul_comm (g^2)]
  rw [hs] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg _))

private theorem dot_of_mulVec {d : ℕ} (L : Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin d → ℝ) : dot x (Lᵀ *ᵥ y) = dot y (L *ᵥ x) :=
  dotProduct_transpose_mulVec L x y

/-- A linear alignment of an approximate and a tight exact frame is invertible
when its Gram error is small. The transpose has the same lower length bound. -/
theorem frame_alignment_lower {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Y V : Matrix (Fin d) J ℝ) {T g m : ℝ}
    (hT : 0 < T) (hg : 0 ≤ g) (hm : 0 < m) (hsmall : m^2 ≤ 1-g/T)
    (hV : V * Vᵀ = T • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hG : (∑ i, ∑ j, ((Yᵀ*Y - Vᵀ*V) i j)^2) ≤ g^2) :
    let L := T⁻¹ • (Y * Vᵀ)
    Function.Surjective Lᵀ.mulVec ∧ ∀ x : Fin d → ℝ,
      m * Real.sqrt (dot x x) ≤ Real.sqrt (dot (Lᵀ *ᵥ x) (Lᵀ *ᵥ x)) := by
  dsimp only
  let L : Matrix (Fin d) (Fin d) ℝ := T⁻¹ • (Y * Vᵀ)
  let E : Matrix J J ℝ := Yᵀ*Y - Vᵀ*V
  have heq : Lᵀ * L = 1 + (T⁻¹ * T⁻¹) • (V * E * Vᵀ) := by
    have hVV : V * (Vᵀ * V) * Vᵀ = (T*T) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [show V * (Vᵀ * V) * Vᵀ = (V * Vᵀ) * (V * Vᵀ) by simp only [Matrix.mul_assoc],
        hV, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hterm : (T⁻¹*T⁻¹) • ((T*T) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      rw [smul_smul, show T⁻¹*T⁻¹*(T*T) = 1 by field_simp, one_smul]
    have hrewrite : V * (Yᵀ * Y) * Vᵀ = V * E * Vᵀ +
        (T*T) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simp only [E, Matrix.mul_sub, Matrix.sub_mul, hVV, sub_add_cancel]
    unfold L
    simp only [transpose_smul_real, transpose_mul, transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [show V * Yᵀ * (Y * Vᵀ) = V * (Yᵀ * Y) * Vᵀ by simp only [Matrix.mul_assoc],
      hrewrite, smul_add, hterm, add_comm]
  have hl (x : Fin d → ℝ) :
      m^2 * dot x x ≤ dot (L *ᵥ x) (L *ᵥ x) := by
    let z : J → ℝ := Vᵀ *ᵥ x
    have hz : dotProduct z z = T * dot x x := by
      change dotProduct (Vᵀ *ᵥ x) (Vᵀ *ᵥ x) = _
      rw [← dotProduct_transpose_mulVec Vᵀ x (Vᵀ *ᵥ x), transpose_transpose]
      rw [mulVec_mulVec, hV, smul_mulVec, one_mulVec]
      simp only [dotProduct, dot, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have hpoint : dot (L *ᵥ x) (L *ᵥ x) =
        dot x x + (T⁻¹ * T⁻¹) * dotProduct z (E *ᵥ z) := by
      have ht := dot_of_mulVec L x (L *ᵥ x)
      rw [mulVec_mulVec, heq, add_mulVec, smul_mulVec, one_mulVec] at ht
      change dotProduct _ _ = _ at ht
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_smul,
        show x ⬝ᵥ (V *ᵥ (E *ᵥ (Vᵀ *ᵥ x))) = z ⬝ᵥ (E *ᵥ z) by
          change _ = (Vᵀ *ᵥ x) ⬝ᵥ (E *ᵥ (Vᵀ *ᵥ x))
          rw [dotProduct_comm (Vᵀ *ᵥ x), ← dotProduct_transpose_mulVec Vᵀ x,
            transpose_transpose]] at ht
      exact ht.symm
    have hbound := matrix_pair_bound E z hg hG
    rw [hz] at hbound
    have hlow : -(g * (T * dot x x)) ≤ dotProduct z (E *ᵥ z) := (abs_le.mp hbound).1
    have hm' := mul_le_mul_of_nonneg_right hsmall (matrix_dot_nonneg x)
    have ht := mul_le_mul_of_nonneg_left hlow (show 0 ≤ T⁻¹*T⁻¹ by positivity)
    rw [hpoint]
    have he : (T⁻¹*T⁻¹) * -(g*(T*dot x x)) = -(g/T)*dot x x := by
      field_simp [hT.ne']
    rw [he] at ht
    linarith only [ht, hm']
  have hn (x : Fin d → ℝ) :
      m * Real.sqrt (dot x x) ≤ Real.sqrt (dot (L *ᵥ x) (L *ᵥ x)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (matrix_dot_nonneg x), Real.sq_sqrt (matrix_dot_nonneg _)]
    exact hl x
  have hLin : Function.Injective L.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change L *ᵥ x = 0 at hx
    have hh := hl x
    have hz : dot (0 : Fin d → ℝ) 0 = 0 := by simp [dot]
    rw [hx, hz] at hh
    exact matrix_dot_eq_zero x (le_antisymm (nonpos_of_mul_nonpos_right hh (sq_pos_of_pos hm))
      (matrix_dot_nonneg x))
  have hsur : Function.Surjective L.mulVec := LinearMap.injective_iff_surjective.mp hLin
  have hLT (x : Fin d → ℝ) :
      m * Real.sqrt (dot x x) ≤ Real.sqrt (dot (Lᵀ *ᵥ x) (Lᵀ *ᵥ x)) := by
    obtain ⟨y, hy⟩ := hsur x
    have hn' := hn y
    rw [hy] at hn'
    let X := Real.sqrt (dot x x)
    let U := Real.sqrt (dot (Lᵀ *ᵥ x) (Lᵀ *ᵥ x))
    let D := Real.sqrt (dot y y)
    have hX : 0 ≤ X := Real.sqrt_nonneg _
    have hU : 0 ≤ U := Real.sqrt_nonneg _
    have hd := dot_abs_le_mul_sqrt y (Lᵀ *ᵥ x)
    rw [dot_of_mulVec L y x, hy, abs_of_nonneg (matrix_dot_nonneg _)] at hd
    change dot x x ≤ D * U at hd
    rw [← Real.sq_sqrt (matrix_dot_nonneg x)] at hd
    change X^2 ≤ D*U at hd
    change m*D ≤ X at hn'
    have hh := mul_le_mul_of_nonneg_right hn' hU
    have hh' : m * X^2 ≤ X*U := by
      nlinarith only [mul_le_mul_of_nonneg_left hd hm.le, hh]
    by_cases hx : X = 0
    · change m*X ≤ U
      simp [hx, hU]
    · have hp : 0 < X := lt_of_le_of_ne hX (Ne.symm hx)
      change m*X ≤ U
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [hh']
  refine ⟨?_, hLT⟩
  change Function.Surjective Lᵀ.mulVecLin
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  change Lᵀ *ᵥ x = 0 at hx
  have hh := hLT x
  rw [hx] at hh
  have hz : dot (0 : Fin d → ℝ) 0 = 0 := by simp [dot]
  rw [hz, Real.sqrt_zero] at hh
  have hs : Real.sqrt (dot x x) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hh hm) (Real.sqrt_nonneg _)
  apply matrix_dot_eq_zero x
  have he := Real.sq_sqrt (matrix_dot_nonneg x)
  rw [hs] at he
  simpa using he.symm

end KLLChordalGap
