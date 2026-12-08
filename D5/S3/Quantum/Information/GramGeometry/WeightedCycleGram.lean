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

end D5.S3.Quantum.Information.GramGeometry.WeightedCycleGram
