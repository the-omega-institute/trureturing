/- GID: D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/WeightedCycleGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Feasibility and rank of weighted chordless Gram cycles. -/
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Omega original.

# Weighted chordless Gram cycles

The interior path has `m + 2` vertices. The two endpoints of the cut come last
in block order, so the full cycle has `m + 4` vertices. -/

namespace D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram

open Matrix
open scoped ComplexOrder MatrixOrder

variable {m : ℕ}

/-- The real tridiagonal interior. Weight `b i` links `i.castSucc` to `i.succ`. -/
def path (b : Fin (m + 1) → ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  fun i j =>
    if i = j then 1
    else if h : i.val + 1 = j.val then b ⟨i.val, by omega⟩
    else if h : j.val + 1 = i.val then b ⟨j.val, by omega⟩
    else 0

/-- The interior block over the scalar field of the Gram matrix. -/
def interior (b : Fin (m + 1) → ℝ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (path b).map Complex.ofReal

/-- The two columns attaching the endpoints to the interior. -/
def links (a c : ℝ) : Matrix (Fin (m + 2)) (Fin 2) ℂ :=
  fun i j => if j = 0 then (if i = 0 then a else 0)
    else (if i = Fin.last (m + 1) then c else 0)

/-- The Gram matrix in interior-first block order. The closing edge is oriented
from endpoint 1 to endpoint 0 within the last block. -/
def cycleGram (b : Fin (m + 1) → ℝ) (a c d : ℝ) (z : ℂ) :
    Matrix (Fin (m + 2) ⊕ Fin 2) (Fin (m + 2) ⊕ Fin 2) ℂ :=
  fromBlocks (interior b) (links a c) (links a c)ᴴ !![1, (d : ℂ) * star z; (d : ℂ) * z, 1]

private theorem kernel_path {b : Fin (m + 1) → ℝ} (hb : ∀ i, b i ≠ 0)
    {x : Fin (m + 2) → ℂ} (hx : interior b *ᵥ x = 0) (hfirst : x 0 = 0) : x = 0 := by
  have h (k : ℕ) (hk : k < m + 2) : x ⟨k, hk⟩ = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · exact hfirst
      let i : Fin (m + 2) := ⟨k, by omega⟩
      let j : Fin (m + 2) := ⟨k + 1, hk⟩
      have hh := congr_fun hx i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] at hh
      · have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
        simpa [interior, path, i, j, hij, hb] using hh
      · intro l _ hlj
        rcases lt_or_ge l.val (k + 1) with hl | hl
        · rw [ih l.val hl l.isLt, mul_zero]
        · have hne : l.val ≠ k + 1 := fun he => hlj (Fin.ext he)
          have h₀ : i ≠ l := fun he => by have := congrArg Fin.val he; simp [i] at this; omega
          have h₁ : i.val + 1 ≠ l.val := by change k + 1 ≠ l.val; omega
          have h₂ : l.val + 1 ≠ i.val := by change l.val + 1 ≠ k; omega
          simp [interior, path, h₀, h₁, h₂]
      · simp
  funext i
  exact h i.val i.isLt

private theorem links_left_mulVec (a c : ℝ) (x : Fin (m + 2) → ℂ) :
    ((links a c)ᴴ *ᵥ x) 0 = (a : ℂ) * x 0 := by
  simp [Matrix.mulVec, dotProduct, links, apply_ite, ite_mul]

/-- In a feasible cycle the interior path is positive definite. -/
theorem interior_posDef {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, b i ≠ 0) (ha : a ≠ 0) (hG : (cycleGram b a c d z).PosSemidef) :
    (interior b).PosDef := by
  have hB : (interior b).PosSemidef := by
    exact hG.submatrix Sum.inl
  rw [hB.posDef_iff_mulVec_injective]
  change Function.Injective (interior b).mulVecLin
  rw [← LinearMap.ker_eq_bot]
  rw [Submodule.eq_bot_iff]
  intro x hx
  change interior b *ᵥ x = 0 at hx
  let y : Fin (m + 2) ⊕ Fin 2 → ℂ := Sum.elim x 0
  have hy : cycleGram b a c d z *ᵥ y = Sum.elim (0 : Fin (m + 2) → ℂ) ((links a c)ᴴ *ᵥ x) := by
    simp [cycleGram, y, fromBlocks_mulVec, hx]
  have hq : star y ⬝ᵥ cycleGram b a c d z *ᵥ y = 0 := by
    rw [hy]
    have hstar : star y = Sum.elim (star x) (0 : Fin 2 → ℂ) := by
      funext i
      cases i <;> simp [y]
    rw [hstar]
    simp [sumElim_dotProduct_sumElim]
  have he := congr_fun (hG.dotProduct_mulVec_zero_iff.mp hq) (Sum.inr 0)
  rw [hy] at he
  change ((links a c)ᴴ *ᵥ x) 0 = 0 at he
  rw [links_left_mulVec, mul_eq_zero] at he
  exact kernel_path hb hx (he.resolve_left (by exact_mod_cast ha))

/-- The actual two-endpoint Schur block. -/
noncomputable def residual (b : Fin (m + 1) → ℝ) (a c d : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, (d : ℂ) * star z; (d : ℂ) * z, 1] -
    (links (m := m) a c)ᴴ * (interior b)⁻¹ * links a c

/-- Feasibility is exactly positive definiteness of the path and positive
semidefiniteness of the endpoint residual. -/
theorem posSemidef_iff_residual {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, b i ≠ 0) (ha : a ≠ 0) :
    (cycleGram b a c d z).PosSemidef ↔ (interior b).PosDef ∧ (residual b a c d z).PosSemidef := by
  have schur (h : (interior b).PosDef) :
      (cycleGram b a c d z).PosSemidef ↔ (residual b a c d z).PosSemidef := by
    let := invertibleOfIsUnitDet _ ((isUnit_iff_isUnit_det _).mp h.isUnit)
    exact PosDef.fromBlocks₁₁ (links a c) _ h
  exact ⟨fun h => have hB := interior_posDef hb ha h; ⟨hB, (schur hB).mp h⟩,
    fun ⟨hB, hS⟩ => (schur hB).mpr hS⟩

private theorem rank_path_block (B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (hB : B.PosDef) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (fromBlocks B 0 0 S).rank = m + 2 + S.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin (m + 2)) (Fin 2) ℂ ℂ
  let A := (fromBlocks B 0 0 S).mulVecLin
  have hmap : Submodule.map e.toLinearMap A.range = B.mulVecLin.range.prod
      S.mulVecLin.range := by
    have h : e.toLinearMap.comp A = (B.mulVecLin.prodMap S.mulVecLin).comp e.toLinearMap := by
      apply LinearMap.ext
      intro v
      change e (fromBlocks B 0 0 S *ᵥ v) = (B *ᵥ (v ∘ Sum.inl), S *ᵥ (v ∘ Sum.inr))
      simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add]
      rfl
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ e.range,
      LinearMap.range_prodMap]
  change Module.finrank ℂ A.range = m + 2 + S.rank
  rw [(e.ofSubmodules _ _ hmap).finrank_eq, (Submodule.prodEquiv _ _).finrank_eq,
    Module.finrank_prod]
  change B.rank + S.rank = _
  rw [rank_of_det_ne_zero hB.det_pos.ne', Fintype.card_fin]

/-- Invertible Schur elimination gives the exact rank contribution of the path. -/
theorem rank_eq_add_residual {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hB : (interior b).PosDef) :
    (cycleGram b a c d z).rank = m + 2 + (residual b a c d z).rank := by
  classical
  let B := interior b
  let E := links (m := m) a c
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, (d : ℂ) * star z; (d : ℂ) * z, 1]
  let := invertibleOfIsUnitDet B ((isUnit_iff_isUnit_det _).mp hB.isUnit)
  let L := fromBlocks (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) 0 (Eᴴ * B⁻¹) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let U := fromBlocks (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (B⁻¹ * E) 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hL : L.det ≠ 0 := by simp [L]
  have hU : U.det ≠ 0 := by simp [U]
  change (fromBlocks B E Eᴴ A).rank = m + 2 + (A - Eᴴ * B⁻¹ * E).rank
  rw [show fromBlocks B E Eᴴ A = L * fromBlocks B 0 0 (A - Eᴴ * B⁻¹ * E) * U
      from fromBlocks_eq_of_invertible₁₁ B E Eᴴ A,
    rank_mul_eq_left_of_det_ne_zero _ _ hU, rank_mul_eq_right_of_det_ne_zero _ _ hL,
    rank_path_block B hB]


/-- Determinant of the full interior path. -/
noncomputable def D (b : Fin (m + 1) → ℝ) : ℝ := (path b).det

/-- The leading principal minor of order one less than the path. -/
noncomputable def L (b : Fin (m + 1) → ℝ) : ℝ :=
  ((path b).submatrix Fin.castSucc Fin.castSucc).det

/-- The trailing principal minor of order one less than the path. -/
noncomputable def R (b : Fin (m + 1) → ℝ) : ℝ :=
  ((path b).submatrix Fin.succ Fin.succ).det

/-- Product of the interior edges. -/
def C (b : Fin (m + 1) → ℝ) : ℝ := ∏ i, b i

/-- The endpoint cofactor sign is `(-1)^(n-1)` for the full cycle order `n`. -/
def sign (m : ℕ) : ℝ := (-1) ^ (m + 3)

private theorem sign_sq (m : ℕ) : sign m ^ 2 = 1 := by
  rw [sign, ← pow_mul, mul_comm, pow_mul]
  norm_num

private theorem det_positive {b : Fin (m + 1) → ℝ} (hB : (interior b).PosDef) :
    0 < D b ∧ 0 < L b ∧ 0 < R b := by
  have finish {k : Type} [Fintype k] [DecidableEq k] (M : Matrix k k ℝ)
      (h : (M.map Complex.ofReal).PosDef) : 0 < M.det := by
    have he : (M.map Complex.ofReal).det = (M.det : ℂ) :=
      (Complex.ofRealHom.map_det M).symm
    have hd := h.det_pos
    rw [he] at hd
    exact_mod_cast hd
  exact ⟨finish (path b) hB, finish _ (hB.submatrix (Fin.castSucc_injective (m + 1))),
    finish _ (hB.submatrix (Fin.succ_injective (m + 1)))⟩

private theorem offMinor (b : Fin (m + 1) → ℝ) :
    ((path b).submatrix Fin.castSucc Fin.succ).det = C b := by
  rw [det_of_isLowerTriangular]
  · apply Finset.prod_congr rfl
    intro i _
    have hne : i.castSucc ≠ i.succ := by
      intro he
      have := congrArg Fin.val he
      simp at this
    simp [path, hne]
  · intro i j hij
    have hlt : i.val < j.val := hij
    have hne : i.castSucc ≠ j.succ := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have h₁ : i.castSucc.val + 1 ≠ j.succ.val := by change i.val + 1 ≠ j.val + 1; omega
    have h₂ : j.succ.val + 1 ≠ i.castSucc.val := by change j.val + 1 + 1 ≠ i.val; omega
    simp only [Matrix.submatrix_apply, path, ite_eq_right hne, dite_eq_right h₁, dite_eq_right h₂]

/-- The three inverse entries controlling the endpoint block, given by signed cofactors. -/
theorem inverse_entries (b : Fin (m + 1) → ℝ) :
    ((interior b)⁻¹) 0 0 = ((R b / D b : ℝ) : ℂ) ∧
    ((interior b)⁻¹) (Fin.last (m + 1)) (Fin.last (m + 1)) = ((L b / D b : ℝ) : ℂ) ∧
    ((interior b)⁻¹) 0 (Fin.last (m + 1)) = ((sign m * C b / D b : ℝ) : ℂ) := by
  have hmap (f g : Fin (m + 1) → Fin (m + 2)) :
      ((interior b).submatrix f g).det = (((path b).submatrix f g).det : ℂ) := by
    exact (Complex.ofRealHom.map_det ((path b).submatrix f g)).symm
  have hdet : (interior b).det = (D b : ℂ) :=
    (Complex.ofRealHom.map_det (path b)).symm
  have hsign : (-1 : ℂ) ^ (m + 1) = (sign m : ℂ) := by
    simp [sign, show m + 3 = (m + 1) + 2 by omega, pow_add]
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, hdet,
    adjugate_fin_succ_eq_det_submatrix, hmap, Fin.succAbove_zero, Fin.succAbove_last]
  simp [L, R, offMinor, hsign, mul_comm, div_eq_mul_inv]

/-- Left and right diagonals and the unsigned path contribution to the closing edge. -/
noncomputable def leftGap (b : Fin (m + 1) → ℝ) (a : ℝ) : ℝ := 1 - a ^ 2 * R b / D b

noncomputable def rightGap (b : Fin (m + 1) → ℝ) (c : ℝ) : ℝ := 1 - c ^ 2 * L b / D b

noncomputable def coupling (b : Fin (m + 1) → ℝ) (a c : ℝ) : ℝ := a * c * C b / D b

/-- The squared off-diagonal modulus at a unit phase. -/
noncomputable def phaseTerm (m : ℕ) (d ρ : ℝ) (z : ℂ) : ℝ :=
  d ^ 2 + ρ ^ 2 - 2 * sign m * d * ρ * z.re

private noncomputable def twoBlock (s t : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(s : ℂ), w; star w, (t : ℂ)]

private theorem link_mul (a c : ℝ) (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (i j : Fin 2) :
    ((links (m := m) a c)ᴴ * M * links (m := m) a c : Matrix (Fin 2) (Fin 2) ℂ) i j =
      (![a, c] i : ℂ) *
        M (![0, Fin.last (m + 1)] i) (![0, Fin.last (m + 1)] j) * (![a, c] j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, links, apply_ite, ite_mul, mul_assoc]

private theorem residual_formula {b : Fin (m + 1) → ℝ} (hB : (interior b).PosDef)
    (a c d : ℝ) (z : ℂ) :
    residual b a c d z = twoBlock (leftGap b a) (rightGap b c)
      ((d : ℂ) * star z - (sign m * coupling b a c : ℝ)) := by
  obtain ⟨h₀, h₁, h₂⟩ := inverse_entries b
  have hH := hB.isHermitian.inv
  have h₃ := hH.apply (Fin.last (m + 1)) 0
  rw [h₂] at h₃
  ext i j
  simp only [residual, Matrix.sub_apply, link_mul]
  fin_cases i <;> fin_cases j <;>
    simp [twoBlock, leftGap, rightGap, coupling, h₀, h₁, h₂, ← h₃, div_eq_mul_inv] <;> ring

private theorem twoBlock_det (s t : ℝ) (w : ℂ) :
    (twoBlock s t w).det = ((s * t - ‖w‖ ^ 2 : ℝ) : ℂ) := by
  simp [twoBlock, det_fin_two, Complex.mul_conj', pow_two]

private theorem twoBlock_psd (s t : ℝ) (w : ℂ) :
    (twoBlock s t w).PosSemidef ↔ 0 ≤ s ∧ 0 ≤ t ∧ ‖w‖ ^ 2 ≤ s * t := by
  constructor
  · intro h
    have hs := h.diag_nonneg (i := 0)
    have ht := h.diag_nonneg (i := 1)
    have hd := h.det_nonneg
    rw [twoBlock_det] at hd
    exact ⟨by simpa [twoBlock] using hs, by simpa [twoBlock] using ht,
      sub_nonneg.mp (by exact_mod_cast hd)⟩
  · rintro ⟨hs, ht, hd⟩
    have H : (twoBlock s t w).IsHermitian := by
      apply IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [twoBlock]
    have hdet := H.det_eq_prod_eigenvalues
    rw [twoBlock_det, Fin.prod_univ_two] at hdet
    have htrace := H.trace_eq_sum_eigenvalues
    rw [trace_fin_two, Fin.sum_univ_two] at htrace
    have hsum : s + t = H.eigenvalues 0 + H.eigenvalues 1 :=
      by simpa [twoBlock] using congrArg Complex.re htrace
    have hprod : s * t - ‖w‖ ^ 2 = H.eigenvalues 0 * H.eigenvalues 1 :=
      by simpa [← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hdet
    have hp : 0 ≤ H.eigenvalues 0 * H.eigenvalues 1 := by linarith
    apply H.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    fin_cases i
    · change 0 ≤ H.eigenvalues 0
      exact le_of_not_gt fun hn => (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hn (by linarith))
    · change 0 ≤ H.eigenvalues 1
      exact le_of_not_gt fun hn => (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (by linarith) hn)

private theorem phaseTerm_eq (d ρ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(d : ℂ) * star z - (sign m * ρ : ℝ)‖ ^ 2 = phaseTerm m d ρ z := by
  rw [Complex.sq_norm]
  have hu : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq, hz]
  rw [Complex.normSq_apply] at hu ⊢
  simp [phaseTerm, Complex.mul_re, Complex.mul_im, pow_two] at hu ⊢
  linear_combination d ^ 2 * hu + ρ ^ 2 * (sign_sq m)

/-- The sharp feasibility criterion for a weighted chordless cycle with a fixed unit phase. -/
theorem feasible_iff {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hz : ‖z‖ = 1) :
    (cycleGram b a c d z).PosSemidef ↔ (interior b).PosDef ∧
      0 ≤ leftGap b a ∧ 0 ≤ rightGap b c ∧
      phaseTerm m d (coupling b a c) z ≤ leftGap b a * rightGap b c := by
  rw [posSemidef_iff_residual (fun i => (hb i).ne') ha.ne']
  exact and_congr_right fun hB => by
    rw [residual_formula hB, twoBlock_psd, phaseTerm_eq _ _ hz]

private theorem rank_twoBlock {x y : ℝ} {w : ℂ} (h : (twoBlock x y w).PosSemidef) :
    ((twoBlock x y w).rank = 2 ↔ ‖w‖ ^ 2 < x * y) ∧
    ((twoBlock x y w).rank = 1 ↔ ‖w‖ ^ 2 = x * y ∧ (0 < x ∨ 0 < y)) ∧
    ((twoBlock x y w).rank = 0 ↔ x = 0 ∧ y = 0) := by
  classical
  let S := twoBlock x y w
  let E := h.1.eigenvalues
  have hx := (twoBlock_psd x y w).mp h
  have hdet := h.1.det_eq_prod_eigenvalues
  rw [twoBlock_det, Fin.prod_univ_two] at hdet
  have hp : x * y - ‖w‖ ^ 2 = E 0 * E 1 := by
    simpa [E, ← Complex.ofReal_pow, Complex.mul_re] using congrArg Complex.re hdet
  have htrace := h.1.trace_eq_sum_eigenvalues
  rw [trace_fin_two, Fin.sum_univ_two] at htrace
  have ht : x + y = E 0 + E 1 := by simpa [E, twoBlock] using congrArg Complex.re htrace
  have h0 : 0 ≤ E 0 := h.eigenvalues_nonneg 0
  have h1 : 0 ≤ E 1 := h.eigenvalues_nonneg 1
  have hr : S.rank = (if E 0 = 0 then 0 else 1) + (if E 1 = 0 then 0 else 1) := by
    change (twoBlock x y w).rank = _
    rw [h.1.rank_eq_card_non_zero_eigs]
    change Fintype.card {i // E i ≠ 0} = _
    rw [Fintype.card_subtype]
    rw [Finset.card_filter, Fin.sum_univ_two]
    simp only [ne_eq, ite_not]
  change (S.rank = 2 ↔ _) ∧ (S.rank = 1 ↔ _) ∧ (S.rank = 0 ↔ _)
  rw [hr]
  by_cases h0' : E 0 = 0 <;> by_cases h1' : E 1 = 0
  · simp [h0', h1'] at hp ht
    have hxy : x = 0 ∧ y = 0 := ⟨by linarith [hx.1, hx.2.1], by linarith [hx.1, hx.2.1]⟩
    simp [h0', h1', hxy]
  · have hp' : ‖w‖ ^ 2 = x * y := by simp [h0'] at hp; linarith
    have ht' : 0 < x ∨ 0 < y := by
      have : 0 < E 1 := lt_of_le_of_ne h1 (Ne.symm h1')
      by_contra! hn
      simp [h0'] at ht
      linarith [hn.1, hn.2]
    simp [h0', h1', hp', ht']
    exact fun hx' hy' => by simp [h0', hx', hy'] at ht; exact h1' ht.symm
  · have hp' : ‖w‖ ^ 2 = x * y := by simp [h1'] at hp; linarith
    have ht' : 0 < x ∨ 0 < y := by
      have : 0 < E 0 := lt_of_le_of_ne h0 (Ne.symm h0')
      by_contra! hn
      simp [h1'] at ht
      linarith [hn.1, hn.2]
    simp [h0', h1', hp', ht']
    exact fun hx' hy' => by simp [h1', hx', hy'] at ht; exact h0' ht.symm
  · have hp' : ‖w‖ ^ 2 < x * y := by
      have := mul_pos (lt_of_le_of_ne h0 (Ne.symm h0')) (lt_of_le_of_ne h1 (Ne.symm h1'))
      linarith
    simp [h0', h1', hp', hp'.ne]
    exact fun hx' hy' => by rw [hx', hy', zero_mul] at hp'; exact (not_lt_of_ge (sq_nonneg _)) hp'

/-- The only feasible ranks are the full order and the two orders immediately below it. -/
theorem rank_cases {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hz : ‖z‖ = 1)
    (hG : (cycleGram b a c d z).PosSemidef) :
    let s := leftGap b a
    let t := rightGap b c
    let q := phaseTerm m d (coupling b a c) z
    let r := (cycleGram b a c d z).rank
    (r = m + 4 ↔ q < s * t) ∧
    (r = m + 3 ↔ q = s * t ∧ (0 < s ∨ 0 < t)) ∧
    (r = m + 2 ↔ s = 0 ∧ t = 0) ∧
    (r = m + 4 ∨ r = m + 3 ∨ r = m + 2) := by
  dsimp only
  obtain ⟨hB, hS⟩ := (posSemidef_iff_residual (fun i => (hb i).ne') ha.ne').mp hG
  rw [residual_formula hB] at hS
  obtain ⟨h₂, h₁, h₀⟩ := rank_twoBlock hS
  rw [phaseTerm_eq _ _ hz] at h₂ h₁
  rw [rank_eq_add_residual hB, residual_formula hB]
  have hbound := rank_le_width (twoBlock (leftGap b a) (rightGap b c)
      ((d : ℂ) * star z - (sign m * coupling b a c : ℝ)))
  exact ⟨by rwa [show ∀ r : ℕ, m + 2 + r = m + 4 ↔ r = 2 by omega],
    by rwa [show ∀ r : ℕ, m + 2 + r = m + 3 ↔ r = 1 by omega],
    by rwa [show ∀ r : ℕ, m + 2 + r = m + 2 ↔ r = 0 by omega],
    by omega⟩

private theorem gram_factor {ι κ : Type*} [Fintype κ] [DecidableEq κ] (V : Matrix κ ι ℂ) :
    gram ℂ (fun j => WithLp.toLp 2 (V.col j)) = Vᴴ * V := by
  rw [Matrix.gram_eq_conjTranspose_mul (EuclideanSpace.basisFun κ ℂ)]
  congr 2

private theorem gram_realization {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} {n : ℕ} :
    (∃ v : ι → EuclideanSpace ℂ (Fin n), gram ℂ v = G) ↔ G.PosSemidef ∧ G.rank ≤ n := by
  classical
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨posSemidef_gram ℂ v, ?_⟩
    let basis := EuclideanSpace.basisFun (Fin n) ℂ
    let V : Matrix (Fin n) ι ℂ := of fun i j => (basis.repr (v j)).ofLp i
    have hV : gram ℂ v = Vᴴ * V := gram_eq_conjTranspose_mul basis v
    rw [hV, rank_conjTranspose_mul_self]
    simpa only [Fintype.card_fin] using rank_le_card_height V
  · rintro ⟨hG, hn⟩
    obtain ⟨A, hA⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := G)).mp hG.nonneg
    change G = Aᴴ * A at hA
    let S := Submodule.span ℂ (Set.range A.col)
    let E := S.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
    have hE : Module.finrank ℂ E = G.rank := by
      rw [hA, rank_conjTranspose_mul_self, rank_eq_finrank_span_cols]
      exact ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).ofSubmodules E S
        (Submodule.map_comap_eq_of_surjective
          (WithLp.linearEquiv 2 ℂ (ι → ℂ)).surjective S)).finrank_eq
    let v : ι → E := fun j => ⟨WithLp.toLp 2 (A.col j), Submodule.subset_span ⟨j, rfl⟩⟩
    have hv : gram ℂ v = G := (gram_factor A).trans hA.symm
    let b := (stdOrthonormalBasis ℂ E).reindex (finCongr hE)
    let W : Matrix (Fin G.rank) (ι) ℂ := of fun i j => (b.repr (v j)).ofLp i
    have hW : Wᴴ * W = G := (gram_eq_conjTranspose_mul b v).symm.trans hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    let U : Matrix (Fin (G.rank + k)) (ι) ℂ :=
      of fun i j => Fin.addCases (W.col j) (fun _ => 0) i
    refine ⟨fun j => WithLp.toLp 2 (U.col j), (gram_factor U).trans ?_⟩
    refine Eq.trans (show Uᴴ * U = Wᴴ * W from ?_) hW
    ext i j
    simp [Matrix.mul_apply, U, Fin.sum_univ_add]

/-- The fixed Gram matrix is realized by unit vectors exactly in the ambient
dimensions at least its complex rank, provided it is positive semidefinite. -/
theorem realization_iff {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ} {n : ℕ} :
    (∃ v : (Fin (m + 2) ⊕ Fin 2) → EuclideanSpace ℂ (Fin n),
      (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = cycleGram b a c d z) ↔
    (cycleGram b a c d z).PosSemidef ∧ (cycleGram b a c d z).rank ≤ n := by
  rw [← gram_realization]
  constructor
  · rintro ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun i => ?_, hv⟩
    have hdiag : cycleGram b a c d z i i = 1 := by
      rcases i with i | i
      · simp [cycleGram, interior, path]
      · fin_cases i <;> rfl
    have h := congrArg Complex.re ((congr_fun (congr_fun hv i) i).trans hdiag)
    change RCLike.re (inner ℂ (v i) (v i)) = 1 at h
    rw [inner_self_eq_norm_sq_to_K] at h
    have hh : ‖v i‖ ^ 2 = (1 : ℝ) := by
      change (Complex.ofReal ‖v i‖ ^ 2).re = 1 at h
      rwa [← Complex.ofReal_pow, Complex.ofReal_re] at h
    apply (sq_eq_sq₀ (norm_nonneg (v i)) (zero_le_one' ℝ)).mp
    rwa [one_pow]

private theorem sign_norm (m : ℕ) : ‖(sign m : ℂ)‖ = 1 := by
  simp [sign, norm_pow]

private theorem phase_eq_of_zero {d ρ : ℝ} {z : ℂ}
    (hd : 0 < d) (hρ : 0 < ρ) (hz : ‖z‖ = 1)
    (h : (d : ℂ) * star z - (sign m * ρ : ℝ) = 0) :
    d = ρ ∧ z = (sign m : ℂ) := by
  have he := sub_eq_zero.mp h
  have hdρ : d = ρ := by
    have hn := congrArg norm he
    simpa [Complex.ofReal_mul, norm_mul, hz, abs_of_pos hd, abs_of_pos hρ, sign, abs_pow] using hn
  subst d
  have hstar : star z = (sign m : ℂ) := by
    apply mul_left_cancel₀ (show (ρ : ℂ) ≠ 0 by exact_mod_cast hρ.ne')
    simpa [mul_comm] using he
  exact ⟨rfl, by simpa using congrArg star hstar⟩

private theorem coupling_pos {b : Fin (m + 1) → ℝ} {a c : ℝ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hc : 0 < c) (hB : (interior b).PosDef) :
    0 < coupling b a c := by
  have hC : 0 < C b := Finset.prod_pos fun i _ => hb i
  exact div_pos (mul_pos (mul_pos ha hc) hC) (det_positive hB).1

/-- If either residual diagonal vanishes, a feasible unit phase is unique. -/
theorem phase_at_zero_diagonal {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hz : ‖z‖ = 1)
    (hG : (cycleGram b a c d z).PosSemidef)
    (hzero : leftGap b a = 0 ∨ rightGap b c = 0) :
    d = coupling b a c ∧ z = (sign m : ℂ) := by
  obtain ⟨hB, hS⟩ := (posSemidef_iff_residual (fun i => (hb i).ne') ha.ne').mp hG
  rw [residual_formula hB, twoBlock_psd] at hS
  have hprod : leftGap b a * rightGap b c = 0 := mul_eq_zero.mpr hzero
  rw [hprod] at hS
  apply phase_eq_of_zero hd (coupling_pos hb ha hc hB) hz
  apply norm_eq_zero.mp
  nlinarith only [hS.2.2, norm_nonneg ((d : ℂ) * star z - (sign m * coupling b a c : ℝ))]

private theorem gap_zero_iff {a D R : ℝ} (ha : 0 < a) (hD : 0 < D) (hR : 0 < R) :
    1 - a ^ 2 * R / D = 0 ↔ a = √(D / R) := by
  have hs := Real.sq_sqrt (div_nonneg hD.le hR.le)
  constructor
  · intro h
    have he : a ^ 2 * R / D = 1 := by linarith
    have he' : a ^ 2 = D / R := by
      apply (eq_div_iff hR.ne').mpr
      simpa using (div_eq_iff hD.ne').mp he
    exact (sq_eq_sq₀ ha.le (Real.sqrt_nonneg _)).mp (he'.trans hs.symm)
  · intro h
    rw [h, hs]
    field_simp
    norm_num

private theorem coupling_roots {b : Fin (m + 1) → ℝ} (hB : (interior b).PosDef) :
    coupling b (√(D b / R b)) (√(D b / L b)) = C b / √(L b * R b) := by
  obtain ⟨hD, hL, hR⟩ := det_positive hB
  have hs : 0 < √(L b * R b) := Real.sqrt_pos.2 (mul_pos hL hR)
  have hroots : √(D b / R b) * √(D b / L b) = D b / √(L b * R b) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  unfold coupling
  rw [hroots]
  field_simp

/-- Every corank-two feasible cycle is obtained by the unique positive-root completion
of a positive definite interior path. -/
theorem corank_two_iff {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hz : ‖z‖ = 1) :
    (cycleGram b a c d z).PosSemidef ∧ (cycleGram b a c d z).rank = m + 2 ↔
    (interior b).PosDef ∧ a = √(D b / R b) ∧ c = √(D b / L b) ∧
      d = C b / √(L b * R b) ∧ z = (sign m : ℂ) := by
  constructor
  · rintro ⟨hG, hr⟩
    have hB := interior_posDef (fun i => (hb i).ne') ha.ne' hG
    obtain ⟨hD, hL, hR⟩ := det_positive hB
    obtain ⟨hs, ht⟩ := (rank_cases hb ha hz hG).2.2.1.mp hr
    obtain ⟨he, hz'⟩ := phase_at_zero_diagonal hb ha hc hd hz hG (Or.inl hs)
    have ha' := (gap_zero_iff ha hD hR).mp hs
    have hc' := (gap_zero_iff hc hD hL).mp ht
    refine ⟨hB, ha', hc', ?_, hz'⟩
    rw [he, ha', hc', coupling_roots hB]
  · rintro ⟨hB, ha', hc', hd', hz'⟩
    obtain ⟨hD, hL, hR⟩ := det_positive hB
    have hs : leftGap b a = 0 := (gap_zero_iff ha hD hR).mpr ha'
    have ht : rightGap b c = 0 := (gap_zero_iff hc hD hL).mpr hc'
    have he : coupling b a c = d := by rw [ha', hc', coupling_roots hB, hd']
    have hS : residual b a c d z = 0 := by
      rw [residual_formula hB, hs, ht, he, hz']
      have hzero : (d : ℂ) * star (sign m : ℂ) - (sign m * d : ℝ) = 0 := by
        simp [mul_comm]
      rw [hzero]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoBlock]
    refine ⟨(posSemidef_iff_residual (fun i => (hb i).ne') ha.ne').mpr
      ⟨hB, hS ▸ PosSemidef.zero⟩, ?_⟩
    simp [rank_eq_add_residual hB, hS]

/-- Completing any positive definite interior gives positive edge weights and
attains the least possible rank at the unique feasible phase. -/
theorem complete_corank_two {b : Fin (m + 1) → ℝ}
    (hb : ∀ i, 0 < b i) (hB : (interior b).PosDef) :
    let a := √(D b / R b)
    let c := √(D b / L b)
    let d := C b / √(L b * R b)
    0 < a ∧ 0 < c ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ = 1 →
        ((cycleGram b a c d z).PosSemidef ↔ z = (sign m : ℂ)) ∧
        ((cycleGram b a c d z).PosSemidef → (cycleGram b a c d z).rank = m + 2) := by
  dsimp only
  obtain ⟨hD, hL, hR⟩ := det_positive hB
  have ha : 0 < √(D b / R b) := by positivity
  have hc : 0 < √(D b / L b) := by positivity
  have hC : 0 < C b := Finset.prod_pos fun i _ => hb i
  have hd : 0 < C b / √(L b * R b) := by positivity
  have hs : leftGap b (√(D b / R b)) = 0 := (gap_zero_iff ha hD hR).mpr rfl
  have ht : rightGap b (√(D b / L b)) = 0 := (gap_zero_iff hc hD hL).mpr rfl
  refine ⟨ha, hc, hd, fun z hz => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro h
    exact (phase_at_zero_diagonal hb ha hc hd hz h (Or.inl hs)).2
  · intro he
    exact ((corank_two_iff hb ha hc hd hz).mpr ⟨hB, rfl, rfl, rfl, he⟩).1
  · intro h
    exact (rank_cases hb ha hz h).2.2.1.mpr ⟨hs, ht⟩

/-- The two successive interior weights in the unequal five-state cycle. -/
noncomputable def fiveWeights : Fin 2 → ℝ := ![1 / 3, 1 / 2]

private theorem five_path :
    path fiveWeights = !![(1 : ℝ), 1 / 3, 0; 1 / 3, 1, 1 / 2; 0, 1 / 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem five_minors :
    D fiveWeights = 23 / 36 ∧ L fiveWeights = 8 / 9 ∧
      R fiveWeights = 3 / 4 ∧ C fiveWeights = 1 / 6 := by
  rw [D, L, R, five_path, det_fin_three, det_fin_two, det_fin_two]
  have hC : C fiveWeights = 1 / 6 := by
    unfold C
    rw [Fin.prod_univ_two]
    norm_num [fiveWeights]
  norm_num [hC]

private theorem five_posDef : (interior fiveWeights).PosDef := by
  let r : ℝ := √(23 / 36)
  have hr : (r : ℂ) * (r : ℂ) = 23 / 36 := by
    have h : r ^ 2 = 23 / 36 := Real.sq_sqrt (by norm_num)
    rw [← sq, ← Complex.ofReal_pow, h]
    norm_num
  let W : Matrix (Fin 3) (Fin 3) ℂ := !![1, ((1 / 3 : ℝ) : ℂ), 0; 0, (r : ℂ), 0; 0, ((1 / 2 : ℝ) : ℂ), 1]
  have hW : Wᴴ * W = interior fiveWeights := by
    ext i j
    have h₂ : (starRingEnd ℂ) 2 = 2 := map_ofNat _ _
    have h₃ : (starRingEnd ℂ) 3 = 3 := map_ofNat _ _
    fin_cases i <;> fin_cases j <;>
      norm_num [interior, five_path, W, Matrix.mul_apply, Fin.sum_univ_three, hr, h₂, h₃]
  have h := hW ▸ posSemidef_conjTranspose_mul_self W
  apply h.posDef_iff_det_ne_zero.mpr
  have he := (Complex.ofRealHom.map_det (path fiveWeights)).symm
  change (interior fiveWeights).det = (D fiveWeights : ℂ) at he
  rw [he, five_minors.1]
  norm_num

/-- The unequal moduli give a single feasible phase and least dimension three.
The existential assertion uses the actual fixed-zero Gram matrix. -/
theorem unequal_five_state (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) :
    let a := √((23 : ℝ) / 27)
    let c := √((23 : ℝ) / 32)
    let d := √((1 : ℝ) / 24)
    (a ^ 2 = 23 / 27 ∧ fiveWeights 0 ^ 2 = 1 / 9 ∧ fiveWeights 1 ^ 2 = 1 / 4 ∧
      c ^ 2 = 23 / 32 ∧ d ^ 2 = 1 / 24) ∧
    ((∃ v : (Fin 3 ⊕ Fin 2) → EuclideanSpace ℂ (Fin n),
      (∀ i, ‖v i‖ = 1) ∧ gram ℂ v = cycleGram fiveWeights a c d z) ↔
      z = 1 ∧ 3 ≤ n) := by
  dsimp only
  obtain ⟨hD, hL, hR, hC⟩ := five_minors
  have hb (i : Fin 2) : 0 < fiveWeights i := by fin_cases i <;> norm_num [fiveWeights]
  have ha : √(D fiveWeights / R fiveWeights) = √((23 : ℝ) / 27) := by
    rw [hD, hR]
    congr 1
    norm_num
  have hc : √(D fiveWeights / L fiveWeights) = √((23 : ℝ) / 32) := by
    rw [hD, hL]
    congr 1
    norm_num
  have hd : C fiveWeights / √(L fiveWeights * R fiveWeights) = √((1 : ℝ) / 24) := by
    rw [hC, hL, hR]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨_, _, _, h⟩ := complete_corank_two hb five_posDef
  have ⟨hphase, hrank⟩ := h z hz
  rw [ha, hc, hd] at hphase hrank
  have hsign : (sign 1 : ℂ) = 1 := by norm_num [sign]
  rw [hsign] at hphase
  refine ⟨?_, ?_⟩
  · exact ⟨Real.sq_sqrt (by norm_num), by norm_num [fiveWeights],
      by norm_num [fiveWeights], Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩
  · rw [realization_iff]
    constructor
    · rintro ⟨hG, hn⟩
      rw [hrank hG] at hn
      exact ⟨hphase.mp hG, hn⟩
    · rintro ⟨he, hn⟩
      have hG := hphase.mpr he
      exact ⟨hG, (hrank hG).symm ▸ hn⟩

/-- Product of the overlaps in path order followed by the oriented closing edge. -/
def cycleProduct (G : Matrix (Fin (m + 2) ⊕ Fin 2) (Fin (m + 2) ⊕ Fin 2) ℂ) : ℂ :=
  G (Sum.inr 0) (Sum.inl 0) *
    (∏ i : Fin (m + 1), G (Sum.inl i.castSucc) (Sum.inl i.succ)) *
    G (Sum.inl (Fin.last (m + 1))) (Sum.inr 1) * G (Sum.inr 1) (Sum.inr 0)

private theorem adjacent_path (b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    interior b i.castSucc i.succ = b i := by
  have hi : i.castSucc ≠ i.succ := fun h => by
    have := congrArg Fin.val h
    simp at this
  simp [interior, path, hi]

/-- In path gauge the normalized oriented product is exactly the closing phase. -/
theorem normalized_product {b : Fin (m + 1) → ℝ} {a c d : ℝ} {z : ℂ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (hz : ‖z‖ = 1) :
    cycleProduct (cycleGram b a c d z) / (‖cycleProduct (cycleGram b a c d z)‖ : ℂ) = z := by
  have he : cycleProduct (cycleGram b a c d z) = (a * C b * c * d : ℝ) * z := by
    unfold cycleProduct
    have h₀ : cycleGram b a c d z (Sum.inr 0) (Sum.inl 0) = a := by simp [cycleGram, links]
    have h₁ : cycleGram b a c d z (Sum.inl (Fin.last (m + 1))) (Sum.inr 1) = c := by
      simp [cycleGram, links]
    have h₂ : cycleGram b a c d z (Sum.inr 1) (Sum.inr 0) = (d : ℂ) * z := rfl
    have he (i : Fin (m + 1)) :
        cycleGram b a c d z (Sum.inl i.castSucc) (Sum.inl i.succ) = b i :=
      adjacent_path b i
    simp only [h₀, h₁, h₂, he, C, Complex.ofReal_mul, Complex.ofReal_prod, mul_assoc]
  have hC : 0 < C b := Finset.prod_pos fun i _ => hb i
  have hp : 0 < a * C b * c * d := by positivity
  rw [he]
  have hne : ((a * C b * c * d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    mul_div_cancel_left₀ _ hne]

private noncomputable def unitPart (x : ℂ) : ℂ := x / (‖x‖ : ℂ)

private theorem unitPart_norm {x : ℂ} (hx : x ≠ 0) : ‖unitPart x‖ = 1 := by
  simp [unitPart, norm_ne_zero_iff.mpr hx]

private theorem unit_cancel {x : ℂ} (hx : ‖x‖ = 1) : x * star x = 1 := by
  simpa [Complex.star_def, hx] using Complex.mul_conj' x

private theorem normalize_edge (p x : ℂ) (hp : ‖p‖ = 1) (hx : x ≠ 0) :
    p * x * star (p * unitPart x) = (‖x‖ : ℂ) := by
  have hnx : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have he : x = (‖x‖ : ℂ) * unitPart x := by
    rw [unitPart, ← mul_div_assoc, mul_div_cancel_left₀ _ hnx]
  have hstep : x * star (unitPart x) = (‖x‖ : ℂ) := by
    calc
      x * star (unitPart x) = (‖x‖ : ℂ) * (unitPart x * star (unitPart x)) := by
        rw [← mul_assoc, ← he]
      _ = _ := by rw [unit_cancel (unitPart_norm hx), mul_one]
  rw [star_mul]
  calc
    p * x * (star (unitPart x) * star p) = (p * star p) * (x * star (unitPart x)) := by ring
    _ = _ := by rw [unit_cancel hp, hstep, one_mul]

/-- The fixed-zero cycle with arbitrary complex entries on its oriented edges. -/
def rawCycle (e : Fin (m + 1) → ℂ) (x y w : ℂ) :
    Matrix (Fin (m + 2) ⊕ Fin 2) (Fin (m + 2) ⊕ Fin 2) ℂ :=
  let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun i j =>
    if i = j then 1
    else if h : i.val + 1 = j.val then e ⟨i.val, by omega⟩
    else if h : j.val + 1 = i.val then star (e ⟨j.val, by omega⟩)
    else 0
  let E : Matrix (Fin (m + 2)) (Fin 2) ℂ := fun i j =>
    if j = 0 then (if i = 0 then star x else 0)
    else (if i = Fin.last (m + 1) then y else 0)
  fromBlocks P E Eᴴ !![1, star w; w, 1]

private theorem partial_norm {e : Fin (m + 1) → ℂ} (he : ∀ i, e i ≠ 0)
    (i : Fin (m + 2)) : ‖Fin.partialProd (fun j => unitPart (e j)) i‖ = 1 := by
  induction i using Fin.inductionOn with
  | zero => simp
  | succ i ih => rw [Fin.partialProd_succ, norm_mul, ih, unitPart_norm (he i), mul_one]

private theorem partial_last (e : Fin (m + 1) → ℂ) :
    Fin.partialProd e (Fin.last (m + 1)) = ∏ j, e j := by
  change ((List.ofFn e).take (m + 1)).prod = _
  have h : (List.ofFn e).length ≤ m + 1 := by simp
  rw [List.take_of_length_le h, List.prod_ofFn]

private theorem raw_product (e : Fin (m + 1) → ℂ) (x y w : ℂ) :
    cycleProduct (rawCycle e x y w) = x * (∏ j, e j) * y * w := by
  unfold cycleProduct
  have hi (i : Fin (m + 1)) : rawCycle e x y w (Sum.inl i.castSucc) (Sum.inl i.succ) = e i := by
    have hn : i.castSucc ≠ i.succ := fun h => by
      have := congrArg Fin.val h
      simp at this
    change (if i.castSucc = i.succ then 1 else if h : i.val + 1 = i.val + 1 then
      e ⟨i.val, by omega⟩ else _) = e i
    simp [hn]
  rw [show rawCycle e x y w (Sum.inr 0) (Sum.inl 0) = x by
      change star (star x) = x; exact star_star _,
    show rawCycle e x y w (Sum.inl (Fin.last (m + 1))) (Sum.inr 1) = y by simp [rawCycle, fromBlocks],
    show rawCycle e x y w (Sum.inr 1) (Sum.inr 0) = w by rfl]
  simp only [hi]

/-- An arbitrary fixed-zero cycle is diagonally unitarily congruent to its path gauge.
The closing phase is the original oriented product divided by its modulus. -/
theorem gauge_raw {e : Fin (m + 1) → ℂ} {x y w : ℂ}
    (he : ∀ i, e i ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    let G := rawCycle e x y w
    let z := cycleProduct G / (‖cycleProduct G‖ : ℂ)
    ‖z‖ = 1 ∧ ∃ u : Fin (m + 2) ⊕ Fin 2 → ℂ, (∀ i, ‖u i‖ = 1) ∧
      (diagonal u)ᴴ * G * diagonal u =
        cycleGram (fun i => ‖e i‖) ‖x‖ ‖y‖ ‖w‖ z := by
  dsimp only
  let p (i : Fin (m + 2)) := unitPart x * Fin.partialProd (fun j => unitPart (e j)) i
  let q := p (Fin.last (m + 1)) * unitPart y
  let u : Fin (m + 2) ⊕ Fin 2 → ℂ := Sum.elim (fun i => star (p i)) (fun j => if j = 0 then 1 else star q)
  have hp (i) : ‖p i‖ = 1 := by simp [p, unitPart_norm hx, partial_norm he]
  have hq : ‖q‖ = 1 := by simp [q, hp, unitPart_norm hy]
  have hp₀ : p 0 = unitPart x := by simp [p]
  have hpstep (i : Fin (m + 1)) : p i.succ = p i.castSucc * unitPart (e i) := by
    simp [p, Fin.partialProd_succ, mul_assoc]
  have hu (i) : ‖u i‖ = 1 := by
    rcases i with i | i
    · simp [u, hp]
    · fin_cases i <;> simp [u, hq]
  have hqprod : q = unitPart x * (∏ j, unitPart (e j)) * unitPart y := by
    dsimp only [q, p]
    rw [partial_last]
  have hprod : cycleProduct (rawCycle e x y w) ≠ 0 := by
    rw [raw_product]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx (Finset.prod_ne_zero_iff.mpr fun i _ => he i)) hy) hw
  have hclose : q * w =
      (‖w‖ : ℂ) * unitPart (cycleProduct (rawCycle e x y w)) := by
    simp only [hqprod, unitPart, raw_product, norm_mul, Complex.norm_prod,
      Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_div_distrib]
    have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have hy' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have he' : (∏ j, (‖e j‖ : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast norm_ne_zero_iff.mpr (he j)
    field_simp
  refine ⟨unitPart_norm hprod, u, hu, ?_⟩
  change _ = cycleGram (fun i => ‖e i‖) ‖x‖ ‖y‖ ‖w‖
    (unitPart (cycleProduct (rawCycle e x y w)))
  rw [diagonal_conjTranspose]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases i with i | i <;> rcases j with j | j
  · have hu' : star u (Sum.inl i) = p i := by
      change star (star (p i)) = p i
      exact star_star _
    rw [hu']
    change p i * (if i = j then 1 else if h : i.val + 1 = j.val then
        e ⟨i.val, by omega⟩ else if h : j.val + 1 = i.val then
        star (e ⟨j.val, by omega⟩) else 0) * star (p j) = (path (fun k => ‖e k‖) i j : ℂ)
    unfold path
    by_cases hij : i = j
    · subst j
      simp only [ite_true, mul_one, Complex.ofReal_one]
      exact unit_cancel (hp i)
    · rw [ite_eq_right hij, ite_eq_right hij]
      by_cases h₁ : i.val + 1 = j.val
      · rw [dite_eq_left h₁, dite_eq_left h₁]
        let k : Fin (m + 1) := ⟨i.val, by omega⟩
        have hi : i = k.castSucc := rfl
        have hj : j = k.succ := Fin.ext h₁.symm
        change p i * e k * star (p j) = (‖e k‖ : ℂ)
        rw [hi, hj, hpstep]
        exact normalize_edge _ _ (hp _) (he _)
      · rw [dite_eq_right h₁, dite_eq_right h₁]
        by_cases h₂ : j.val + 1 = i.val
        · rw [dite_eq_left h₂, dite_eq_left h₂]
          let k : Fin (m + 1) := ⟨j.val, by omega⟩
          have hj : j = k.castSucc := rfl
          have hi : i = k.succ := Fin.ext h₂.symm
          change p i * star (e k) * star (p j) = (‖e k‖ : ℂ)
          rw [hi, hj, hpstep]
          simpa [star_mul, mul_comm, mul_left_comm, mul_assoc] using
            congrArg star (normalize_edge (p k.castSucc) (e k) (hp _) (he _))
        · simp [h₂]
  · fin_cases j
    · by_cases hi : i = 0
      · subst i
        simpa [u, rawCycle, cycleGram, fromBlocks, conjTranspose_apply, links, hp₀, star_mul, mul_comm] using
          congrArg star (normalize_edge 1 x (by simp) hx)
      · simp [u, rawCycle, cycleGram, fromBlocks, links, hi]
    · by_cases hi : i = Fin.last (m + 1)
      · subst i
        simpa [u, q, rawCycle, cycleGram, fromBlocks, conjTranspose_apply, links] using normalize_edge _ y (hp _) hy
      · simp [u, rawCycle, cycleGram, fromBlocks, links, hi]
  · have hE : rawCycle e x y w (Sum.inr i) (Sum.inl j) =
        star (if i = 0 then (if j = 0 then star x else 0)
          else if j = Fin.last (m + 1) then y else 0) := rfl
    rw [hE]
    fin_cases i
    · by_cases hj : j = 0
      · subst j
        simpa [u, cycleGram, links, hp₀] using normalize_edge 1 x (by simp) hx
      · simp [u, cycleGram, links, hj]
    · by_cases hj : j = Fin.last (m + 1)
      · subst j
        simpa [u, q, cycleGram, links, star_mul, mul_comm, mul_left_comm, mul_assoc] using
          congrArg star (normalize_edge (p (Fin.last (m + 1))) y (hp _) hy)
      · simp [u, cycleGram, links, hj]
  · fin_cases i <;> fin_cases j
    · simp [u, rawCycle, cycleGram, fromBlocks]
    · simpa [u, rawCycle, cycleGram, fromBlocks, star_mul, mul_comm] using congrArg star hclose
    · simpa [u, rawCycle, cycleGram, fromBlocks] using hclose
    · simpa [u, rawCycle, cycleGram, fromBlocks] using unit_cancel hq

/-- Passing to path gauge keeps both positivity and the least-dimension rank. -/
theorem raw_cycle_invariants {e : Fin (m + 1) → ℂ} {x y w : ℂ}
    (he : ∀ i, e i ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    let G := rawCycle e x y w
    let z := cycleProduct G / (‖cycleProduct G‖ : ℂ)
    let H := cycleGram (fun i => ‖e i‖) ‖x‖ ‖y‖ ‖w‖ z
    (G.PosSemidef ↔ H.PosSemidef) ∧ G.rank = H.rank := by
  dsimp only
  obtain ⟨_, u, hu, h⟩ := gauge_raw he hx hy hw
  have hU : IsUnit (diagonal u) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ he => by have h := hu i; simp [he] at h
  rw [← h]
  exact ⟨(hU.posSemidef_star_left_conjugate_iff).symm, by
    rw [rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hU),
      rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det (diagonal u)ᴴ).mp hU.star)]⟩

private theorem phase_minimum (d ρ : ℝ) (hd : 0 < d) (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (d - ρ) ^ 2 ≤ phaseTerm m d ρ z ∧
      (phaseTerm m d ρ z = (d - ρ) ^ 2 ↔ z = (sign m : ℂ)) := by
  let u : ℂ := (sign m : ℂ) * z
  have hu : ‖u‖ = 1 := by rw [show u = (sign m : ℂ) * z from rfl, norm_mul, sign_norm, hz, mul_one]
  have hre : u.re = sign m * z.re := by simp [u, Complex.mul_re]
  have hle : u.re ≤ 1 := (Complex.re_le_norm u).trans_eq hu
  have hdelta : phaseTerm m d ρ z - (d - ρ) ^ 2 = (2 * d * ρ) * (1 - u.re) := by
    unfold phaseTerm
    rw [hre]
    ring
  have hcoef : 0 < 2 * d * ρ := by positivity
  refine ⟨sub_nonneg.mp (hdelta ▸ mul_nonneg hcoef.le (sub_nonneg.mpr hle)), ?_⟩
  constructor
  · intro h
    have hRe : u.re = 1 := by
      rw [h, sub_self, eq_comm, mul_eq_zero] at hdelta
      exact (sub_eq_zero.mp (hdelta.resolve_left hcoef.ne')).symm
    have hsq := Complex.sq_norm_sub_sq_re u
    rw [hu, hRe, sub_self] at hsq
    have him : u.im = 0 := by nlinarith
    have he : u = 1 := Complex.ext hRe him
    have hsign : (sign m : ℂ) * (sign m : ℂ) = 1 := by
      exact_mod_cast (show sign m * sign m = 1 by rw [← sq, sign_sq])
    calc
      z = (sign m : ℂ) * u := by rw [show u = (sign m : ℂ) * z from rfl, ← mul_assoc, hsign, one_mul]
      _ = (sign m : ℂ) := by rw [he, mul_one]
  · rintro rfl
    unfold phaseTerm
    simp only [Complex.ofReal_re]
    linear_combination (-2 * d * ρ) * sign_sq m

/-- Feasibility with the phase free, including a singleton at the tight lower bound. -/
theorem phase_exists_and_tight {b : Fin (m + 1) → ℝ} {a c d : ℝ}
    (hb : ∀ i, 0 < b i) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    let s := leftGap b a
    let t := rightGap b c
    let ρ := coupling b a c
    ((∃ z : ℂ, ‖z‖ = 1 ∧ (cycleGram b a c d z).PosSemidef) ↔
      (interior b).PosDef ∧ 0 ≤ s ∧ 0 ≤ t ∧ (d - ρ) ^ 2 ≤ s * t) ∧
    ((interior b).PosDef → 0 ≤ s → 0 ≤ t → (d - ρ) ^ 2 = s * t →
      ∀ z : ℂ, ‖z‖ = 1 → ((cycleGram b a c d z).PosSemidef ↔ z = (sign m : ℂ))) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨z, hz, hG⟩
      obtain ⟨hB, hs, ht, hq⟩ := (feasible_iff hb ha hz).mp hG
      exact ⟨hB, hs, ht, (phase_minimum d _ hd (coupling_pos hb ha hc hB) hz).1.trans hq⟩
    · rintro ⟨hB, hs, ht, hq⟩
      refine ⟨(sign m : ℂ), sign_norm m, (feasible_iff hb ha (sign_norm m)).mpr ⟨hB, hs, ht, ?_⟩⟩
      rw [(phase_minimum d _ hd (coupling_pos hb ha hc hB) (sign_norm m)).2.mpr rfl]
      exact hq
  · intro hB hs ht hmin z hz
    have h := phase_minimum (m := m) d _ hd (coupling_pos hb ha hc hB) hz
    rw [feasible_iff hb ha hz, ← hmin]
    exact ⟨fun H => h.2.mp (le_antisymm H.2.2.2 h.1),
      fun he => ⟨hB, hs, ht, (h.2.mpr he).le⟩⟩

end D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram
