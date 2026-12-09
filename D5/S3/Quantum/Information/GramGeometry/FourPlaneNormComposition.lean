/- GID: D5/S3/Quantum/Information/GramGeometry/FourPlaneNormComposition
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/FourPlaneNormComposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rank-four core determines the purity and rank of a real five-by-five norm composition. -/

import D5.S3.Quantum.Foundation.FlatRealCompositionGram
import D5.S3.Quantum.Information.GramGeometry.CycleGramSupport
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.Information.GramGeometry.CycleGramSupport (rank_fromBlocks_schur)

namespace D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition

private theorem trace_rowGrams {ρ a b : Type*} [Fintype ρ] [Fintype a] [Fintype b]
    (A : Matrix ρ a ℝ) (B : Matrix ρ b ℝ) :
    ((A * Aᵀ) * (B * Bᵀ)).trace = ((Aᵀ * B) * (Bᵀ * A)).trace := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]

/-- The trace of the square of a real Gram with the specified covariance
decomposition and inner products of its partial isometries. The dimension
of the three frame domains is arbitrary. -/
private theorem trace_square_of_covariance {ρ κ ι : Type*}
    [Fintype ρ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (G : Matrix ρ κ ℝ) (U L R : Matrix ρ ι ℝ) (d : Matrix ρ Unit ℝ) (θ : ℝ)
    (hU : Uᵀ * U = 1) (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) (hd : dᵀ * d = 1)
    (hUL : Uᵀ * L = 0) (hUR : Uᵀ * R = 0) (hLd : Lᵀ * d = 0) (hRd : Rᵀ * d = 0)
    (hCross : (Lᵀ * R) * (Lᵀ * R)ᵀ = θ^2 • (1 : Matrix ι ι ℝ))
    (hCorner : (Uᵀ * d)ᵀ * (Uᵀ * d) = θ^2 • (1 : Matrix Unit Unit ℝ))
    (hG : G * Gᵀ = (Fintype.card ι : ℝ) • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ) :
    ((Gᵀ * G) * (Gᵀ * G)).trace =
      (Fintype.card ι : ℝ)^3 + 2 * Fintype.card ι + 1 + 4 * Fintype.card ι * θ^2 := by
  let n := (Fintype.card ι : ℝ)
  let P := U * Uᵀ
  let Q := L * Lᵀ
  let S := R * Rᵀ
  let D := d * dᵀ
  have hPP : (P * P).trace = n := by simp [P, n, trace_rowGrams, hU]
  have hQQ : (Q * Q).trace = n := by simp [Q, n, trace_rowGrams, hL]
  have hSS : (S * S).trace = n := by simp [S, n, trace_rowGrams, hR]
  have hDD : (D * D).trace = 1 := by simp [D, trace_rowGrams, hd]
  have hPQ : (P * Q).trace = 0 := by simp [P, Q, trace_rowGrams, hUL]
  have hPS : (P * S).trace = 0 := by simp [P, S, trace_rowGrams, hUR]
  have hQD : (Q * D).trace = 0 := by simp [Q, D, trace_rowGrams, hLd]
  have hSD : (S * D).trace = 0 := by simp [S, D, trace_rowGrams, hRd]
  have hQS : (Q * S).trace = n * θ^2 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hCross
    simp [Q, S, trace_rowGrams, hCross, n, mul_comm]
  have hDP : (D * P).trace = θ^2 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hCorner
    simp [D, P, trace_rowGrams, hCorner]
  rw [← trace_rowGrams G G, hG]
  change (((n • P + Q + S + D) * (n • P + Q + S + D)).trace) =
    n^3 + 2*n + 1 + 4*n*θ^2
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm Q P, Matrix.trace_mul_comm S P, Matrix.trace_mul_comm S Q,
    Matrix.trace_mul_comm P D, Matrix.trace_mul_comm D Q, Matrix.trace_mul_comm D S,
    hPP, hQQ, hSS, hDD, hPQ, hPS, hQD, hSD, hQS, hDP]
  ring

/-- With four columns in each frame, the raw trace of the square is
\(73+16\theta^2\). -/
private theorem trace_square_of_four_plane_covariance {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (G : Matrix ρ κ ℝ) (U L R : Matrix ρ (Fin 4) ℝ) (d : Matrix ρ Unit ℝ) (θ : ℝ)
    (hU : Uᵀ * U = 1) (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) (hd : dᵀ * d = 1)
    (hUL : Uᵀ * L = 0) (hUR : Uᵀ * R = 0) (hLd : Lᵀ * d = 0) (hRd : Rᵀ * d = 0)
    (hCross : (Lᵀ * R) * (Lᵀ * R)ᵀ = θ^2 • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (hCorner : (Uᵀ * d)ᵀ * (Uᵀ * d) = θ^2 • (1 : Matrix Unit Unit ℝ))
    (hG : G * Gᵀ = (4 : ℝ) • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ) :
    ((Gᵀ * G) * (Gᵀ * G)).trace = 73 + 16*θ^2 := by
  have hG' : G * Gᵀ = (Fintype.card (Fin 4) : ℝ) • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hG
  have h := trace_square_of_covariance G U L R d θ hU hL hR hd hUL hUR hLd hRd hCross hCorner hG'
  norm_num at h
  exact h

/-- If the cross Gram of two isometric frames has scalar column Gram,
the second frame contributes all of its columns or lies in the first frame's span. -/
private theorem rank_joined_frames {ρ a b : Type*} [Fintype ρ] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b]
    (P : Matrix ρ a ℝ) (W : Matrix ρ b ℝ) (t : ℝ)
    (hP : Pᵀ * P = 1) (hW : Wᵀ * W = 1)
    (hOverlap : (Pᵀ * W)ᵀ * (Pᵀ * W) = t • (1 : Matrix b b ℝ)) :
    (fromCols P W).rank = Fintype.card a + if t = 1 then 0 else Fintype.card b := by
  let E := Pᵀ * W
  have hE : Eᵀ = Wᵀ * P := by simp [E, Matrix.transpose_mul]
  have hGram : (fromCols P W)ᵀ * fromCols P W =
      fromBlocks (1 : Matrix a a ℝ) E Eᵀ (1 : Matrix b b ℝ) := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hP, hW, hE]
  have hSchur := rank_fromBlocks_schur (1 : Matrix a a ℝ) E Eᵀ (1 : Matrix b b ℝ) isUnit_one
  have hInv : (1 : Matrix a a ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
  rw [hInv, Matrix.mul_one, hOverlap] at hSchur
  have hDefect : (1 : Matrix b b ℝ) - t • (1 : Matrix b b ℝ) =
      (1 - t) • (1 : Matrix b b ℝ) := by rw [sub_smul, one_smul]
  rw [← Matrix.rank_transpose_mul_self, hGram, hSchur, hDefect]
  by_cases ht : t = 1
  · simp [ht]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr (Ne.symm ht)))]
    simp [ht]

/-- The rank of the full Gram follows from its weighted covariance and the
inner products of three frames and the normal column. -/
private theorem rank_of_covariance {ρ κ ι : Type*}
    [Fintype ρ] [Fintype κ] [Fintype ι] [DecidableEq ι]
    (G : Matrix ρ κ ℝ) (U L R : Matrix ρ ι ℝ) (d : Matrix ρ Unit ℝ)
    (σ θ : ℝ) (hσ : σ ≠ 0)
    (hU : Uᵀ * U = 1) (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) (hd : dᵀ * d = 1)
    (hUL : Uᵀ * L = 0) (hUR : Uᵀ * R = 0) (hLd : Lᵀ * d = 0) (hRd : Rᵀ * d = 0)
    (hCross : (Lᵀ * R) * (Lᵀ * R)ᵀ = θ^2 • (1 : Matrix ι ι ℝ))
    (hCorner : (Uᵀ * d)ᵀ * (Uᵀ * d) = θ^2 • (1 : Matrix Unit Unit ℝ))
    (hG : G * Gᵀ = σ^2 • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ) :
    (Gᵀ * G).rank = 2 * Fintype.card ι + if θ^2 = 1 then 0 else Fintype.card ι + 1 := by
  let P := fromCols U R
  let W := fromCols L d
  have hRU : Rᵀ * U = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hUR
  have hdL : dᵀ * L = 0 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hLd
  have hP : Pᵀ * P = 1 := by
    simp [P, Matrix.transpose_fromCols,
      hU, hR, hRU, hUR, Matrix.fromBlocks_one]
  have hW : Wᵀ * W = 1 := by
    simp [W, Matrix.transpose_fromCols,
      hL, hd, hdL, hLd, Matrix.fromBlocks_one]
  have hE : Pᵀ * W = fromBlocks (0 : Matrix ι ι ℝ) (Uᵀ * d) (Rᵀ * L) 0 := by
    simp [P, W, Matrix.transpose_fromCols, hUL, hRd]
  have hOverlap : (Pᵀ * W)ᵀ * (Pᵀ * W) =
      θ^2 • (1 : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hCross hCorner
    rw [hE, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hCross, hCorner]
    conv_rhs => rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
  have hRank := rank_joined_frames P W (θ^2) hP hW hOverlap
  let join (s : ℝ) := fromCols (fromCols (s • U) R) W
  let scaleCore (t : ℝ) : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ Unit)) ((ι ⊕ ι) ⊕ (ι ⊕ Unit)) ℝ :=
    fromBlocks (fromBlocks (t • (1 : Matrix ι ι ℝ)) 0 0 1) 0 0 1
  have hScale (s t : ℝ) : join s * scaleCore t = join (s * t) := by
    simp [join, scaleCore, Matrix.fromCols_mul_fromBlocks, Matrix.mul_smul, smul_smul, mul_comm]
  have hUnscale : join σ * scaleCore σ⁻¹ = join 1 := by
    simpa only [mul_inv_cancel₀ hσ] using hScale σ σ⁻¹
  have hScaleFromOne : join 1 * scaleCore σ = join σ := by
    simpa only [one_mul] using hScale 1 σ
  have hUnweighted : (join σ).rank = (join 1).rank := by
    apply le_antisymm
    · rw [← hScaleFromOne]
      exact Matrix.rank_mul_le_left _ _
    · rw [← hUnscale]
      exact Matrix.rank_mul_le_left _ _
  have hCov : join σ * (join σ)ᵀ = G * Gᵀ := by
    rw [hG]
    simp [join, W, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two, add_assoc,
      add_left_comm]
  calc
    (Gᵀ * G).rank = G.rank := Matrix.rank_transpose_mul_self G
    _ = (G * Gᵀ).rank := (Matrix.rank_self_mul_transpose G).symm
    _ = (join σ * (join σ)ᵀ).rank := by rw [hCov]
    _ = (join σ).rank := Matrix.rank_self_mul_transpose _
    _ = (join 1).rank := hUnweighted
    _ = _ := by
      simpa [join, P, Fintype.card_sum, two_mul] using hRank

/-- In the four-plane decomposition the Gram has rank eight at unit overlap
and rank thirteen at every nonnegative overlap below one. -/
private theorem rank_of_four_plane_covariance {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (G : Matrix ρ κ ℝ) (U L R : Matrix ρ (Fin 4) ℝ) (d : Matrix ρ Unit ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ)
    (hU : Uᵀ * U = 1) (hL : Lᵀ * L = 1) (hR : Rᵀ * R = 1) (hd : dᵀ * d = 1)
    (hUL : Uᵀ * L = 0) (hUR : Uᵀ * R = 0) (hLd : Lᵀ * d = 0) (hRd : Rᵀ * d = 0)
    (hCross : (Lᵀ * R) * (Lᵀ * R)ᵀ = θ^2 • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (hCorner : (Uᵀ * d)ᵀ * (Uᵀ * d) = θ^2 • (1 : Matrix Unit Unit ℝ))
    (hG : G * Gᵀ = (4 : ℝ) • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ) :
    (Gᵀ * G).rank = if θ = 1 then 8 else 13 := by
  have hG' : G * Gᵀ = (2 : ℝ)^2 • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ := by
    norm_num
    exact hG
  have h := rank_of_covariance G U L R d 2 θ (by norm_num)
    hU hL hR hd hUL hUR hLd hRd hCross hCorner hG'
  have hSq : θ^2 = 1 ↔ θ = 1 := by
    constructor
    · intro h
      nlinarith
    · rintro rfl
      norm_num
  simp only [hSq] at h
  by_cases he : θ = 1 <;> simpa [he] using h

private abbrev Factor (ρ a b : Type*) := Matrix ρ ((a ⊕ Unit) × (b ⊕ Unit)) ℝ

private def core {ρ a b : Type*} (G : Factor ρ a b) : Matrix ρ (a × b) ℝ :=
  G.submatrix id fun p => (Sum.inl p.1, Sum.inl p.2)

private def leftWing {ρ a b : Type*} (G : Factor ρ a b) : Matrix ρ a ℝ :=
  G.submatrix id fun i => (Sum.inl i, Sum.inr ())

private def rightWing {ρ a b : Type*} (G : Factor ρ a b) : Matrix ρ b ℝ :=
  G.submatrix id fun j => (Sum.inr (), Sum.inl j)

private def corner {ρ a b : Type*} (G : Factor ρ a b) : Matrix ρ Unit ℝ :=
  G.submatrix id fun _ => (Sum.inr (), Sum.inr ())

private theorem split_mulVec {ρ a b : Type*} [Fintype a] [Fintype b]
    (G : Factor ρ a b) (x : a → ℝ) (y : b → ℝ) (s t : ℝ) :
    G *ᵥ productVector (Sum.elim x fun _ => s) (Sum.elim y fun _ => t) =
      core G *ᵥ productVector x y + t • (leftWing G *ᵥ x) +
        s • (rightWing G *ᵥ y) + (s*t) • (corner G).col () := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fintype.sum_unique, Finset.sum_add_distrib,
    productVector, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    core, leftWing, rightWing, corner, Matrix.submatrix_apply, id_eq, Matrix.col_apply]
  have hleft :
      (∑ i : a, G k (Sum.inl i, Sum.inr ()) * (x i * t)) =
        t * ∑ i : a, G k (Sum.inl i, Sum.inr ()) * x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hright :
      (∑ j : b, G k (Sum.inr (), Sum.inl j) * (s * y j)) =
        s * ∑ j : b, G k (Sum.inr (), Sum.inl j) * y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hleft, hright]
  ring

private theorem dotProduct_sum_elim {ι : Type*} [Fintype ι] (u : ι → ℝ) (z : ℝ) :
    (Sum.elim u (fun _ : Unit => z)) ⬝ᵥ (Sum.elim u (fun _ : Unit => z)) =
      u ⬝ᵥ u + z*z := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem split_norm {ρ a b : Type*} [Fintype ρ] [Fintype a] [Fintype b]
    (G : Factor ρ a b)
    (h : ∀ (u : a ⊕ Unit → ℝ) (v : b ⊕ Unit → ℝ),
      let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (x : a → ℝ) (y : b → ℝ) (s t : ℝ) :
    let w := core G *ᵥ productVector x y + t • (leftWing G *ᵥ x) +
      s • (rightWing G *ᵥ y) + (s*t) • (corner G).col ()
    w ⬝ᵥ w = (x ⬝ᵥ x + s*s) * (y ⬝ᵥ y + t*t) := by
  have hxy := h (Sum.elim x fun _ => s) (Sum.elim y fun _ => t)
  dsimp only at hxy ⊢
  simpa only [split_mulVec, dotProduct_sum_elim] using hxy

private theorem wing_inner_products {ρ a b : Type*}
    [Fintype ρ] [Fintype a] [Fintype b]
    (G : Factor ρ a b)
    (h : ∀ (u : a ⊕ Unit → ℝ) (v : b ⊕ Unit → ℝ),
      let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (x : a → ℝ) (y : b → ℝ) :
    let w := core G *ᵥ productVector x y
    let l := leftWing G *ᵥ x
    let r := rightWing G *ᵥ y
    let d := (corner G).col ()
    l ⬝ᵥ l = x ⬝ᵥ x ∧ r ⬝ᵥ r = y ⬝ᵥ y ∧ d ⬝ᵥ d = 1 ∧
    w ⬝ᵥ l = 0 ∧ w ⬝ᵥ r = 0 ∧ l ⬝ᵥ d = 0 ∧ r ⬝ᵥ d = 0 ∧
    l ⬝ᵥ r = -(w ⬝ᵥ d) := by
  dsimp only
  have hl := split_norm G h x 0 0 1
  have hr := split_norm G h 0 y 1 0
  have hd := split_norm G h 0 0 1 1
  have hwl₁ := split_norm G h x y 0 1
  have hwl₂ := split_norm G h x y 0 (-1)
  have hwr₁ := split_norm G h x y 1 0
  have hwr₂ := split_norm G h x y (-1) 0
  have hld₁ := split_norm G h x 0 1 1
  have hld₂ := split_norm G h x 0 (-1) 1
  have hrd₁ := split_norm G h 0 y 1 1
  have hrd₂ := split_norm G h 0 y 1 (-1)
  have h₁₁ := split_norm G h x y 1 1
  have h₁₂ := split_norm G h x y 1 (-1)
  have h₂₁ := split_norm G h x y (-1) 1
  have h₂₂ := split_norm G h x y (-1) (-1)
  have hxzero (u : a → ℝ) : productVector u (0 : b → ℝ) = 0 := by ext ⟨i,j⟩; simp [productVector]
  have hyzero (v : b → ℝ) : productVector (0 : a → ℝ) v = 0 := by ext ⟨i,j⟩; simp [productVector]
  dsimp only at hl hr hd hwl₁ hwl₂ hwr₁ hwr₂ hld₁ hld₂ hrd₁ hrd₂ h₁₁ h₁₂ h₂₁ h₂₂
  simp [hxzero, hyzero] at hl hr hd hwl₁ hwl₂ hwr₁ hwr₂ hld₁ hld₂ hrd₁ hrd₂ h₁₁ h₁₂ h₂₁ h₂₂
  refine ⟨hl, hr, hd, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct_comm]
      at hwl₁ hwl₂ ⊢
    linarith only [hwl₁, hwl₂]
  · simp [dotProduct_comm]
      at hwr₁ hwr₂ ⊢
    linarith only [hwr₁, hwr₂]
  · simp [dotProduct_comm]
      at hld₁ hld₂ ⊢
    linarith only [hld₁, hld₂]
  · simp [dotProduct_comm]
      at hrd₁ hrd₂ ⊢
    linarith only [hrd₁, hrd₂]
  · simp [dotProduct_comm]
      at h₁₁ h₁₂ h₂₁ h₂₂ ⊢
    linarith only [h₁₁, h₁₂, h₂₁, h₂₂]

private theorem col_gram_of_scaled_norm {ρ a : Type*} [Fintype ρ] [Fintype a] [DecidableEq a]
    (M : Matrix ρ a ℝ) (c : ℝ) (h : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = c * (x ⬝ᵥ x)) :
    Mᵀ * M = c • (1 : Matrix a a ℝ) := by
  have hdiag (i : a) : M.col i ⬝ᵥ M.col i = c := by
    simpa only [Matrix.mulVec_single_one, single_one_dotProduct, Pi.single_eq_same, mul_one] using
      h (Pi.single i (1 : ℝ))
  ext i j
  change M.col i ⬝ᵥ M.col j = c * (1 : Matrix a a ℝ) i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.one_apply_eq, mul_one] using hdiag i
  · have hp := h (Pi.single i (1 : ℝ) + Pi.single j 1)
    simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, add_dotProduct, dotProduct_add,
      single_one_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      Pi.single_eq_of_ne (Ne.symm hij), zero_add, add_zero, mul_add, mul_one] at hp
    rw [Matrix.one_apply_ne hij, mul_zero]
    linarith only [hp, hdiag i, hdiag j, dotProduct_comm (M.col j) (M.col i)]

private theorem productVector_single {a b : Type*} [DecidableEq a] [DecidableEq b] (i : a) (j : b) :
    productVector (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = Pi.single (i,j) 1 := by
  funext ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [productVector, Prod.mk.injEq, hi, hj, eq_comm]

/-- The side slices and the corner of a norm-composing factor are isometric.
The mixed side Gram is the negative coefficient matrix of the core paired with
the corner. This identity holds for arbitrary finite core dimensions. -/
private theorem wing_gram_of_norm_composition {ρ a b : Type*}
    [Fintype ρ] [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (G : Matrix ρ ((a ⊕ Unit) × (b ⊕ Unit)) ℝ)
    (h : ∀ (u : a ⊕ Unit → ℝ) (v : b ⊕ Unit → ℝ),
      let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v)) :
    let L : Matrix ρ a ℝ := G.submatrix id (fun i => (Sum.inl i, Sum.inr ()))
    let R : Matrix ρ b ℝ := G.submatrix id (fun j => (Sum.inr (), Sum.inl j))
    let d : Matrix ρ Unit ℝ := G.submatrix id (fun _ => (Sum.inr (), Sum.inr ()))
    let B : Matrix a b ℝ := fun i j => G.col (Sum.inl i, Sum.inl j) ⬝ᵥ d.col ()
    Lᵀ * L = 1 ∧ Rᵀ * R = 1 ∧ dᵀ * d = 1 ∧
      Lᵀ * d = 0 ∧ Rᵀ * d = 0 ∧ Lᵀ * R = -B := by
  dsimp only
  have probe (i : a) (j : b) :=
    wing_inner_products G h (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hL := col_gram_of_scaled_norm (leftWing G) 1 (fun x => by
    simpa only [one_mul] using (wing_inner_products G h x 0).1)
  have hR := col_gram_of_scaled_norm (rightWing G) 1 (fun y => by
    simpa only [one_mul] using (wing_inner_products G h 0 y).2.1)
  rw [one_smul] at hL hR
  refine ⟨hL, hR, ?_, ?_, ?_, ?_⟩
  · ext i j
    cases i
    cases j
    exact (wing_inner_products G h 0 0).2.2.1
  · ext i j
    cases j
    change (leftWing G).col i ⬝ᵥ (corner G).col () = 0
    have e := (wing_inner_products G h (Pi.single i (1 : ℝ)) (0 : b → ℝ)).2.2.2.2.2.1
    simpa only [Matrix.mulVec_single_one] using e
  · ext i j
    cases j
    change (rightWing G).col i ⬝ᵥ (corner G).col () = 0
    have e := (wing_inner_products G h (0 : a → ℝ) (Pi.single i (1 : ℝ))).2.2.2.2.2.2.1
    simpa only [Matrix.mulVec_single_one] using e
  · ext i j
    change (leftWing G).col i ⬝ᵥ (rightWing G).col j = -((core G).col (i,j) ⬝ᵥ (corner G).col ())
    have e := (probe i j).2.2.2.2.2.2.2
    simpa only [productVector_single, Matrix.mulVec_single_one] using e


private def leftSlice {ρ ι : Type*} [Fintype ι] (C : Matrix ρ (ι × ι) ℝ) (x : ι → ℝ) :
    Matrix ρ ι ℝ := fun k j => ∑ i, C k (i,j) * x i

private def rightSlice {ρ ι : Type*} [Fintype ι] (C : Matrix ρ (ι × ι) ℝ) (y : ι → ℝ) :
    Matrix ρ ι ℝ := fun k i => ∑ j, C k (i,j) * y j

private theorem leftSlice_mulVec {ρ ι : Type*} [Fintype ι] (C : Matrix ρ (ι × ι) ℝ)
    (x y : ι → ℝ) : leftSlice C x *ᵥ y = C *ᵥ productVector x y := by
  ext k
  simp only [leftSlice, Matrix.mulVec, dotProduct, Finset.sum_mul, productVector,
    Fintype.sum_prod_type, mul_assoc]
  exact Finset.sum_comm

private theorem rightSlice_mulVec {ρ ι : Type*} [Fintype ι] (C : Matrix ρ (ι × ι) ℝ)
    (x y : ι → ℝ) : rightSlice C y *ᵥ x = C *ᵥ productVector x y := by
  ext k
  simp only [rightSlice, Matrix.mulVec, dotProduct, Finset.sum_mul, productVector,
    Fintype.sum_prod_type, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (x i) (y j)]

private theorem and_slices_of_projector {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (P : Matrix ρ ρ ℝ) (C : Matrix ρ (ι × ι) ℝ) (hC : P * C = C)
    (x y : ι → ℝ) :
    P * leftSlice C x = leftSlice C x ∧ P * rightSlice C y = rightSlice C y := by
  constructor
  · ext k j
    calc
      _ = leftSlice (P * C) x k j := by
        simp only [leftSlice, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by rw [hC]
  · ext k i
    calc
      _ = rightSlice (P * C) y k i := by
        simp only [rightSlice, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := by rw [hC]

private theorem projected_row_gram_of_scaled_norm {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (U M : Matrix ρ ι ℝ) (c : ℝ) (hU : Uᵀ * U = 1)
    (hProjected : (U * Uᵀ) * M = M)
    (hM : ∀ z, (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = c * (z ⬝ᵥ z)) :
    M * Mᵀ = c • (U * Uᵀ) := by
  let X := Uᵀ * M
  have hFactor : U * X = M := by simpa [X, Matrix.mul_assoc] using hProjected
  have hx : Xᵀ * X = c • (1 : Matrix ι ι ℝ) := by
    have h := col_gram_of_scaled_norm M c hM
    rwa [← hFactor, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U X,
      hU, Matrix.one_mul] at h
  have hxx : X * Xᵀ = c • (1 : Matrix ι ι ℝ) := by
    by_cases hc : c = 0
    · have hnorm (i : ι) : (X.col i) ⬝ᵥ (X.col i) = 0 := by
        have hh := congrFun (congrFun hx i) i
        change X.col i ⬝ᵥ X.col i = (c • (1 : Matrix ι ι ℝ)) i i at hh
        simpa [hc] using hh
      have hX : X = 0 := by
        ext k i
        exact congrFun (dotProduct_self_eq_zero.mp (hnorm i)) k
      simp [hX, hc]
    · have hScaled : Xᵀ * (c⁻¹ • X) = 1 := by
        rw [Matrix.mul_smul, hx, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hInv := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl ι)).mp hScaled
      rw [Matrix.smul_mul] at hInv
      have hh := congrArg (fun Y : Matrix ι ι ℝ => c • Y) hInv
      simpa only [smul_smul, mul_inv_cancel₀ hc, one_smul] using hh
  rw [← hFactor, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X Xᵀ Uᵀ,
    hxx, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

private theorem core_norm {ρ a b : Type*} [Fintype ρ] [Fintype a] [Fintype b]
    (G : Factor ρ a b)
    (h : ∀ (u : a ⊕ Unit → ℝ) (v : b ⊕ Unit → ℝ),
      let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (x : a → ℝ) (y : b → ℝ) :
    let w := core G *ᵥ productVector x y
    w ⬝ᵥ w = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simpa using split_norm G h x y 0 0

private theorem slice_covariances {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (G : Factor ρ ι ι)
    (h : ∀ (u v : ι ⊕ Unit → ℝ), let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (U : Matrix ρ ι ℝ) (hU : Uᵀ * U = 1)
    (hCore : (U * Uᵀ) * core G = core G)
    (x y : ι → ℝ) :
    leftSlice (core G) x * (leftSlice (core G) x)ᵀ = (x ⬝ᵥ x) • (U * Uᵀ) ∧
    rightSlice (core G) y * (rightSlice (core G) y)ᵀ = (y ⬝ᵥ y) • (U * Uᵀ) := by
  have hs := and_slices_of_projector (U * Uᵀ) (core G) hCore x y
  constructor
  · apply projected_row_gram_of_scaled_norm U _ _ hU hs.1
    intro z
    rw [leftSlice_mulVec]
    exact core_norm G h x z
  · apply projected_row_gram_of_scaled_norm U _ _ hU hs.2
    intro z
    rw [rightSlice_mulVec]
    simpa only [mul_comm] using core_norm G h z y


private theorem orthogonal_to_projector_of_slice {ρ ι : Type*}
    [Fintype ρ] [Fintype ι]
    (U M : Matrix ρ ι ℝ) (d : ρ → ℝ) (hRow : M * Mᵀ = U * Uᵀ)
    (hOrth : ∀ z, d ⬝ᵥ (M *ᵥ z) = 0) :
    Uᵀ *ᵥ d = 0 := by
  have hM : Mᵀ *ᵥ d = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [Matrix.dotProduct_transpose_mulVec, hOrth]
  apply dotProduct_self_eq_zero.mp
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, ← hRow,
    ← Matrix.mulVec_mulVec, hM, Matrix.mulVec_zero, dotProduct_zero]

private theorem wings_orthogonal_to_core {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (G : Factor ρ ι ι)
    (h : ∀ (u v : ι ⊕ Unit → ℝ), let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (U : Matrix ρ ι ℝ) (hU : Uᵀ * U = 1)
    (hCore : (U * Uᵀ) * core G = core G) :
    Uᵀ * leftWing G = 0 ∧ Uᵀ * rightWing G = 0 := by
  constructor
  · ext k i
    let x : ι → ℝ := Pi.single i 1
    have hSlice : leftSlice (core G) x * (leftSlice (core G) x)ᵀ = U * Uᵀ := by
      simpa [x] using (slice_covariances G h U hU hCore x 0).1
    have hcol := orthogonal_to_projector_of_slice U (leftSlice (core G) x)
      ((leftWing G).col i) hSlice (fun y => by
        rw [leftSlice_mulVec, dotProduct_comm]
        simpa only [x, Matrix.mulVec_single_one] using (wing_inner_products G h x y).2.2.2.1)
    exact congrFun hcol k
  · ext k j
    let y : ι → ℝ := Pi.single j 1
    have hSlice : rightSlice (core G) y * (rightSlice (core G) y)ᵀ = U * Uᵀ := by
      simpa [y] using (slice_covariances G h U hU hCore 0 y).2
    have hcol := orthogonal_to_projector_of_slice U (rightSlice (core G) y)
      ((rightWing G).col j) hSlice (fun x => by
        rw [rightSlice_mulVec, dotProduct_comm]
        simpa only [y, Matrix.mulVec_single_one] using (wing_inner_products G h x y).2.2.2.2.1)
    exact congrFun hcol k

private theorem split_covariance {ρ a b : Type*} [Fintype a] [Fintype b] (G : Factor ρ a b) :
    G * Gᵀ = core G * (core G)ᵀ + leftWing G * (leftWing G)ᵀ +
      rightWing G * (rightWing G)ᵀ + corner G * (corner G)ᵀ := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fintype.sum_unique, Finset.sum_add_distrib,
    core, leftWing, rightWing, corner, Matrix.submatrix_apply, id_eq]
  ring

private theorem core_covariance {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (G : Factor ρ ι ι)
    (h : ∀ (u v : ι ⊕ Unit → ℝ), let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (U : Matrix ρ ι ℝ) (hU : Uᵀ * U = 1)
    (hCore : (U * Uᵀ) * core G = core G) :
    core G * (core G)ᵀ = (Fintype.card ι : ℝ) • (U * Uᵀ) := by
  have hSlice (i : ι) :
      leftSlice (core G) (Pi.single i 1) * (leftSlice (core G) (Pi.single i 1))ᵀ =
        U * Uᵀ := by
    simpa using (slice_covariances G h U hU hCore (Pi.single i 1) 0).1
  have hSingle (i : ι) : leftSlice (core G) (Pi.single i 1) =
      (core G).submatrix id (fun j => (i,j)) := by
    ext k j
    simp [leftSlice, Matrix.submatrix_apply, Pi.single_apply, mul_ite]
  ext k l
  calc
    _ = ∑ i : ι, (
      leftSlice (core G) (Pi.single i 1) * (leftSlice (core G) (Pi.single i 1))ᵀ) k l := by
      simp only [hSingle, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        id_eq, Fintype.sum_prod_type]
    _ = _ := by
      simp only [hSlice, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Matrix.smul_apply, smul_eq_mul]


private def cornerPairing {ρ ι : Type*} [Fintype ρ] (C : Matrix ρ (ι × ι) ℝ)
    (d : ρ → ℝ) : Matrix ι ι ℝ := fun i j => C.col (i,j) ⬝ᵥ d

private theorem cornerPairing_mulVec {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (C : Matrix ρ (ι × ι) ℝ) (d : ρ → ℝ) (x : ι → ℝ) :
    (cornerPairing C d)ᵀ *ᵥ x = (leftSlice C x)ᵀ *ᵥ d := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cornerPairing,
    Matrix.col_apply, leftSlice, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem overlap_of_projected_core {ρ ι : Type*}
    [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (G : Factor ρ ι ι)
    (h : ∀ (u v : ι ⊕ Unit → ℝ), let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (U : Matrix ρ ι ℝ) (hU : Uᵀ * U = 1)
    (hCore : (U * Uᵀ) * core G = core G) :
    let d := (corner G).col ()
    let p := Uᵀ *ᵥ d
    let B := cornerPairing (core G) d
    B * Bᵀ = (p ⬝ᵥ p) • (1 : Matrix ι ι ℝ) := by
  dsimp only
  let d := (corner G).col ()
  let p := Uᵀ *ᵥ d
  let B := cornerPairing (core G) d
  change B * Bᵀ = (p ⬝ᵥ p) • (1 : Matrix ι ι ℝ)
  rw [← Matrix.transpose_transpose B]
  change (Bᵀ)ᵀ * Bᵀ = _
  apply col_gram_of_scaled_norm
  intro x
  let M := leftSlice (core G) x
  have hRow : M * Mᵀ = (x ⬝ᵥ x) • (U * Uᵀ) :=
    (slice_covariances G h U hU hCore x 0).1
  have hp : d ⬝ᵥ ((U * Uᵀ) *ᵥ d) = p ⬝ᵥ p := by
    rw [← Matrix.mulVec_mulVec]
    simpa only [Matrix.transpose_transpose, p] using
      Matrix.dotProduct_transpose_mulVec Uᵀ d (Uᵀ *ᵥ d)
  have hB : Bᵀ *ᵥ x = Mᵀ *ᵥ d := cornerPairing_mulVec _ _ _
  rw [hB, ← Matrix.dotProduct_transpose_mulVec Mᵀ d (Mᵀ *ᵥ d), Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hRow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hp, mul_comm]

private theorem projection_norm_le_one {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]
    (U : Matrix ρ ι ℝ) (d : ρ → ℝ) (hU : Uᵀ * U = 1) (hd : d ⬝ᵥ d = 1) :
    (Uᵀ *ᵥ d) ⬝ᵥ (Uᵀ *ᵥ d) ≤ 1 := by
  let p := Uᵀ *ᵥ d
  have hProj : d ⬝ᵥ (U *ᵥ p) = p ⬝ᵥ p :=
    (Matrix.dotProduct_transpose_mulVec U p d).symm
  have hNorm : (U *ᵥ p) ⬝ᵥ (U *ᵥ p) = p ⬝ᵥ p := by
    rw [← Matrix.dotProduct_transpose_mulVec U p (U *ᵥ p), Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  have hnonneg : 0 ≤ (d - U *ᵥ p) ⬝ᵥ (d - U *ᵥ p) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hNorm, hProj,
    dotProduct_comm (U *ᵥ p) d, hProj, hd] at hnonneg
  change p ⬝ᵥ p ≤ 1
  linarith

/-- A norm-composing five-by-five factor whose four-by-four core is contained
in the range of a four-column isometric frame has the exact squared trace
and rank determined by the projection of its normal-normal column. -/
private theorem trace_and_rank_of_projected_four_plane {ρ : Type*} [Fintype ρ]
    (G : Matrix ρ ((Fin 4 ⊕ Unit) × (Fin 4 ⊕ Unit)) ℝ)
    (h : ∀ (u v : Fin 4 ⊕ Unit → ℝ), let w := G *ᵥ productVector u v
      w ⬝ᵥ w = (u ⬝ᵥ u) * (v ⬝ᵥ v))
    (U : Matrix ρ (Fin 4) ℝ) (hU : Uᵀ * U = 1)
    (hCore :
      let C := G.submatrix id (fun ij : Fin 4 × Fin 4 => (Sum.inl ij.1, Sum.inl ij.2))
      (U * Uᵀ) * C = C) :
    let p := Uᵀ *ᵥ G.col (Sum.inr (), Sum.inr ())
    let θ := Real.sqrt (p ⬝ᵥ p)
    0 ≤ θ ∧ θ ≤ 1 ∧
      ((Gᵀ * G) * (Gᵀ * G)).trace = 73 + 16*θ^2 ∧
      (Gᵀ * G).rank = if θ = 1 then 8 else 13 := by
  dsimp only
  let L := leftWing G
  let R := rightWing G
  let d := corner G
  let p := Uᵀ *ᵥ d.col ()
  let θ := Real.sqrt (p ⬝ᵥ p)
  change 0 ≤ θ ∧ θ ≤ 1 ∧
    ((Gᵀ * G) * (Gᵀ * G)).trace = 73 + 16*θ^2 ∧ (Gᵀ * G).rank = if θ = 1 then 8 else 13
  obtain ⟨hL, hR, hd, hLd, hRd, hLR⟩ := wing_gram_of_norm_composition G h
  obtain ⟨hUL, hUR⟩ := wings_orthogonal_to_core G h U hU hCore
  have hp : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have htheta : θ^2 = p ⬝ᵥ p := Real.sq_sqrt hp
  have htheta₀ : 0 ≤ θ := Real.sqrt_nonneg _
  have htheta₁ : θ ≤ 1 := by
    have hn := projection_norm_le_one U (d.col ()) hU (wing_inner_products G h 0 0).2.2.1
    change p ⬝ᵥ p ≤ 1 at hn
    nlinarith only [hn, htheta, htheta₀]
  have hCorner : (Uᵀ * d)ᵀ * (Uᵀ * d) = θ^2 • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    cases i
    cases j
    change p ⬝ᵥ p = (θ^2 • (1 : Matrix Unit Unit ℝ)) () ()
    simpa using htheta.symm
  have hCross : (Lᵀ * R) * (Lᵀ * R)ᵀ = θ^2 • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    change Lᵀ * R = -(cornerPairing (core G) (d.col ())) at hLR
    rw [hLR, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, htheta]
    exact overlap_of_projected_core G h U hU hCore
  have hCov : G * Gᵀ = (4 : ℝ) • (U * Uᵀ) + L * Lᵀ + R * Rᵀ + d * dᵀ := by
    rw [split_covariance, core_covariance G h U hU hCore]
    norm_num [L, R, d]
  exact ⟨htheta₀, htheta₁,
    trace_square_of_four_plane_covariance G U L R d θ hU hL hR hd hUL hUR hLd hRd hCross hCorner hCov,
    rank_of_four_plane_covariance G U L R d θ htheta₀ hU hL hR hd hUL hUR hLd hRd hCross hCorner hCov⟩


/-- An aligned four-by-four core of rank four supplies its own orthonormal
frame. The first left slice spans the core and determines the projection of
the normal-normal column. -/
theorem trace_and_rank_of_rank_four_core {ρ : Type*} [Fintype ρ]
    (G : Matrix ρ ((Fin 4 ⊕ Unit) × (Fin 4 ⊕ Unit)) ℝ)
    :
    let productExpectation := fun A : Matrix ρ ((Fin 4 ⊕ Unit) × (Fin 4 ⊕ Unit)) ℝ =>
      fun u v => let w := A *ᵥ productVector u v
      w ⬝ᵥ w
    (∀ (u v : Fin 4 ⊕ Unit → ℝ), productExpectation G u v = (u ⬝ᵥ u) * (v ⬝ᵥ v)) →
    (G.submatrix id (fun ij : Fin 4 × Fin 4 => (Sum.inl ij.1, Sum.inl ij.2))).rank = 4 →
    let U : Matrix ρ (Fin 4) ℝ := G.submatrix id (fun j => (Sum.inl 0, Sum.inl j))
    let p := Uᵀ *ᵥ G.col (Sum.inr (), Sum.inr ())
    let θ := Real.sqrt (p ⬝ᵥ p)
    0 ≤ θ ∧ θ ≤ 1 ∧ ((Gᵀ * G) * (Gᵀ * G)).trace = 73 + 16*θ^2 ∧
      (Gᵀ * G).rank = if θ = 1 then 8 else 13 := by
  dsimp only
  intro h hRank
  let C := core G
  let U : Matrix ρ (Fin 4) ℝ := C.submatrix id (fun j => (0,j))
  have hSlice : leftSlice C (Pi.single 0 1) = U := by
    ext k j
    simp [leftSlice, U, Matrix.submatrix_apply, Pi.single_apply, mul_ite]
  have hU : Uᵀ * U = 1 := by
    have hNorm (v : Fin 4 → ℝ) : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = 1 * (v ⬝ᵥ v) := by
      rw [← hSlice, leftSlice_mulVec]
      simpa using core_norm G h (Pi.single 0 1) v
    simpa using col_gram_of_scaled_norm U 1 hNorm
  have hRankU : U.rank = 4 := by
    rw [← Matrix.rank_transpose_mul_self, hU, Matrix.rank_one, Fintype.card_fin]
  have hRange : LinearMap.range U.mulVecLin = LinearMap.range C.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨(0,j), rfl⟩
    · exact hRankU.trans hRank.symm
  have hProj : (U * Uᵀ) * C = C := by
    ext k j
    have hj : C.col j ∈ LinearMap.range C.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      exact Matrix.mulVec_single_one C j
    rw [← hRange] at hj
    obtain ⟨v, hv⟩ := hj
    change ((U * Uᵀ) *ᵥ C.col j) k = C.col j k
    change U *ᵥ v = C.col j at hv
    rw [← hv, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  exact trace_and_rank_of_projected_four_plane G h U hU hProj

#print axioms trace_and_rank_of_rank_four_core

end D5.S3.Quantum.Information.GramGeometry.FourPlaneNormComposition
